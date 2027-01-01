// Independent finite audit. Run from the repository root, with C++17.
// Read the blocks from the mathematical notes, not from the Python checker.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <regex>
#include <set>
#include <stdexcept>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using namespace std;

void require(bool ok, const string& reason) {
    if (!ok) throw runtime_error(reason);
}

const string alphabet = "abcd";
using WordList = vector<string>;

string rotate_word(string s, int n) {
    for (char& c : s) c = 'a' + (c - 'a' + n) % 4;
    return s;
}

// Base 2^16 packs four counts. Neither a doubled count nor the sum
// of any two counts reaches 2^16 for words of length at most 4095.
bool square(const string& s, int limit = 4095) {
    uint64_t p[4096];
    int n = int(s.size());
    if (n >= 4096) throw length_error("packed count bound");
    p[0] = 0;
    for (int i = 0; i < n; ++i)
        p[i+1] = p[i] + (uint64_t(1) << (16 * (s[i] - 'a')));
    for (int h = 1; h <= min(limit, n/2); ++h)
        for (int i = 0; i + 2*h <= n; ++i)
            if (p[i] + p[i+2*h] == 2*p[i+h]) return true;
    return false;
}

bool blocked(const string& s, int lo, int hi, int limit = 4095) {
    for (int i = lo; i <= hi; ++i)
        for (char c : alphabet)
            if (!square(string(s).insert(i, 1, c), limit)) return false;
    return true;
}

int counts[13]{}, extremal[13]{};
void brute(const string& w) {
    if (square(w)) return;
    ++counts[w.size()];
    if (blocked(w, 0, w.size())) ++extremal[w.size()];
    if (w.size() < 12)
        for (char c : alphabet) brute(w+c);
}

// Use D-coordinates throughout. In these coordinates moving a rounded
// cut by one source position adds scale_factor times a unit vector.
using Vec = array<int, 4>;
using Cuts = set<pair<Vec, int>>;
struct Transform {
    int scale;
    Vec row;
};
constexpr Transform standard{43435, {-701,-531,4059,-2316}};
void add_cuts(Cuts& dest, string w, bool left, bool base = false, Transform op = standard) {
    if (left) reverse(w.begin(), w.end());
    for (int col = 0; col < 4; ++col) {
        Vec p{};
        if (left) p[col] = op.scale;
        dest.emplace(p, col);
        for (char c : w) {
            for (int i = 0; i < 4; ++i)
                p[i] += (left ? -1 : 1) * op.row[(c-'a'+col+4-i)%4];
            dest.emplace(p, col);
        }
        if (base)
            for (int i = 0; i < 4; ++i)
                require(p[i] == op.scale * (i == col), "bad base matrix");
    }
}

void verify(const Cuts& first, const Cuts& middle, const Cuts& last, int scale_factor = standard.scale) {
    int count = 0, compatible = 0;
    for (const auto& [a,i] : first)
        for (const auto& [b,j] : middle)
            for (const auto& [c,k] : last) {
                ++count;
                Vec x{};
                for (int d = 0; d < 4; ++d) x[d] = a[d]+c[d]-2*b[d];
                if (x[0] % scale_factor) continue;
                ++compatible;
                bool ok = false;
                for (int mask = 0; mask < 8; ++mask) {
                    Vec y = x;
                    if (mask & 1) y[i] -= scale_factor;
                    if (mask & 2) y[j] += 2*scale_factor;
                    if (mask & 4) y[k] -= scale_factor;
                    if (y == Vec{}) ok = true;
                }
                require(ok, "failed rounding");
            }
    cout << "examined " << count << " triples, rounded " << compatible << '\n';
}


void audit_count() {
    ifstream note("notes/017-count.md");
    string line;
    vector<string> common, x, y;
    vector<pair<int,string>> edits;
    regex edit(R"(\(([0-9]+),([abcd]+)\))");
    while (getline(note, line)) {
        if (line.size() > 4 && line.substr(1,3) == " = ") {
            if (string("PUS").find(line[0]) != string::npos)
                common.push_back(line.substr(4));
            if (line[0] == 'x' || line[0] == 'y') {
                istringstream input(line.substr(4));
                string token;
                while (input >> token) (line[0] == 'x' ? x : y).push_back(token);
            }
        }
        if (line.empty() || line[0] != '(') continue;
        for (sregex_iterator it(line.begin(), line.end(), edit), end; it != end; ++it)
            edits.emplace_back(stoi((*it)[1]), (*it)[2]);
    }
    require(common.size()==3 && x.size()==4 && y.size()==3 && edits.size()==29,
            "count data missing");
    WordList ordinary, left, right;
    set<string> code;
    for (auto& a : x) for (auto& b : y) {
        string w = common[0] + a + common[1] + b + common[2];
        require(w.size()==109 && w.find_first_not_of(alphabet)==string::npos, "image");
        ordinary.push_back(w);
        for (int j=0; j<4; ++j) code.insert(rotate_word(w,j));
    }
    require(code.size()==48, "duplicate image");
    for (size_t i=0; i<edits.size(); ++i) {
        auto [drop, piece] = edits[i];
        require(drop<=109 && piece.size()<=12, "edit bound");
        if (i<12) left.push_back(piece+ordinary.front().substr(drop));
        else right.push_back(ordinary.front().substr(0,109-drop)+piece);
    }
    set<int> sums;
    for (auto& a : left) for (auto& b : right) sums.insert(a.size()+b.size());
    for (int i=110; i<=218; ++i) require(sums.count(i), "uncovered count length");

    // Canonical first-occurrence patterns distinguish the ends modulo renaming.
    set<string> shapes;
    WordList ends = left;
    for (auto s : right) ends.emplace_back(s.rbegin(),s.rend());
    for (auto& s : ends) {
        require(s.size() >= 19, "short end");
        string pattern, seen;
        for (char c : s.substr(0,19)) {
            if (seen.find(c) == string::npos) seen += c;
            pattern += alphabet[seen.find(c)];
        }
        require(seen.size() == 4 && shapes.insert(pattern).second, "end collision");
    }
    cout << "distinct oriented patterns " << shapes.size() << '\n';
    constexpr Transform op{71613, {-5749,3625,2099,682}};
    Cuts mid;
    for (auto& a : ordinary) add_cuts(mid,a,false,true,op);
    Cuts first=mid, last=mid;
    for (auto& a : left) add_cuts(first,a,true,false,op);
    for (auto& b : right) add_cuts(last,b,false,false,op);
    verify(first,mid,last,op.scale);
    // Use all ordered pairs of distinct source letters without symmetry reduction.
    int pairs=0;
    for (int i=0; i<4; ++i) for (int j=0; j<4; ++j) if (i!=j) {
        for (auto& a : ordinary) {
            auto front = rotate_word(a,i);
            auto back = rotate_word(a,j);
            for (auto& b : right) {
                auto w = front+rotate_word(b,j);
                require(!square(w) && blocked(w,54,w.size(),20), "109 right");
                ++pairs;
            }
            for (auto& b : left) {
                auto w = rotate_word(b,i)+back;
                require(!square(w) && blocked(w,0,b.size()+54,20), "109 left");
                ++pairs;
            }
            for (auto& b : ordinary) {
                auto w = front+rotate_word(b,j);
                require(!square(w) && blocked(w,54,163,20), "109 middle");
                ++pairs;
            }
        }
    }
    cout << "109-letter count audit passed for " << pairs << " pairs\n";
}

int main() {
    brute("");
    for (int i = 0; i <= 12; ++i) {
        cout << i << " avoiding " << counts[i] << " extremal " << extremal[i] << '\n';
        require(extremal[i] == (i == 12 ? 48 : 0), "short word count");
    }
    ifstream examples("scripts/research/017-witnesses.txt");
    string w, base;
    for (int i = 12; i <= 170; ++i) {
        require(bool(examples >> w) && int(w.size()) == i &&
                w.find_first_not_of(alphabet) == string::npos, "bad word");
        require(!square(w) && blocked(w, 0, i), "invalid witness");
    }
    require(!(examples >> w), "extra witness");
    ifstream uniform_note("notes/017-construction.md");
    while (getline(uniform_note, w))
        if (regex_match(w, regex("[abcd]{85}"))) base += w;
    require(base.size() == 85, "base not unique");
    ifstream lengths_note("notes/017-lengths.md");
    WordList left, right;
    regex edit(R"(\(([0-9]+),([abcd]+)\))");
    while (getline(lengths_note, w)) {
        if (w.empty() || w.front() != '(') continue;
        for (sregex_iterator it(w.begin(), w.end(), edit), end; it != end; ++it) {
            int drop = stoi((*it)[1]);
            string piece = (*it)[2];
            require(drop <= 85 && piece.size() <= 10, "bad edit");
            if (left.size() < 14) left.push_back(piece + base.substr(drop));
            else right.push_back(base.substr(0, 85-drop) + piece);
        }
    }
    require(left.size() == 14 && right.size() == 10, "incomplete table");
    const string L = "cd"+base.substr(2), R = base.substr(0,82)+"dbd";
    Cuts mid;
    add_cuts(mid, base, false, true);
    Cuts all = mid, first = mid, last = mid;
    add_cuts(all, L, true);
    add_cuts(all, R, false);
    verify(all, all, all);
    for (auto& x : left) add_cuts(first, x, true);
    for (auto& y : right) add_cuts(last, y, false);
    verify(first, mid, last);

    // Rotate both source letters so the first one is a.
    for (int b = 1; b < 4; ++b) {
        for (auto& x : {L, base}) for (auto& y : {base, R}) {
            w = x + rotate_word(y,b);
            require(!square(w) && blocked(w,x==L ? 0 : 1,y==R ? 170 : 85,7), "uniform");
        }
        w = base + rotate_word(base,b);
        require(!square(w) && blocked(w,42,127,15), "inner");
        for (auto& x : left) {
            w = x + rotate_word(base,b);
            require(!square(w) && blocked(w,0,x.size()+42,15), "left");
        }
        for (auto& y : right) {
            w = base + rotate_word(y,b);
            require(!square(w) && blocked(w,42,w.size(),15), "right");
        }
    }
    set<int> sums;
    int triples = 0;
    for (auto& x : left) for (auto& y : right) {
        sums.insert(x.size()+y.size());
        for (int b = 1; b < 4; ++b) for (int c = 0; c < 4; ++c) if (b != c) {
            w = x + rotate_word(base,b) + rotate_word(y,c);
            require(!square(w) && blocked(w,0,w.size(),15), "three blocks");
            ++triples;
        }
    }
    for (int n = 86; n <= 170; ++n) require(sums.count(n), "missing length");
    cout << "159 witnesses, local pairs and " << triples << " three-block tests OK\n";
    audit_count();
}
