import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# A374717: De Vlieger's closed form — Lean formalisation

The sequence A374717 is defined by: `a n = n` if `n` is a power of two;
otherwise, writing `n = 2^j + k` with `2^j` the greatest power of two not
exceeding `n`, `a n` is the least novel number of the form `q i * a k`,
where `q i = prime (2^i)` (1-indexed prime, so `q 0 = 2, q 1 = 3, q 2 = 7`)
and "novel" means not among `a 1, …, a (n-1)`.

De Vlieger's formula (OEIS comment, 2024-08-09) says
`a n = ∏ i, q i ^ c i`, where `c i` is the number of `1`-bits of `n - 1`
having exactly `i` zeros in total to their right.

We formalise the greedy rule as the predicate `GreedyRule`, define the
closed form `b` via the list `zlist n` of zero-counts of the `1`-bits of
`n - 1` (so `b n = ∏ z ∈ zlist n, q z`, and the exponent of `q i` in
`b n` is `c i = (zlist n).count i`), and prove that `b` satisfies the
greedy rule and that any sequence satisfying the rule equals `b`.
The permutation property is prior work and is not claimed here.
-/

namespace A374717

open List

/-- `q i = prime (2^i)` with 1-indexed `prime`, i.e. the `(2^i - 1)`-th
prime in 0-indexed `Nat.nth` terms: `q 0 = 2, q 1 = 3, q 2 = 7, q 3 = 19`. -/
noncomputable def q (i : ℕ) : ℕ := Nat.nth Nat.Prime (2 ^ i - 1)

/-- The list of zero-counts of the `1`-bits of `n - 1`, in increasing
order of bit position: if the `1`-bit positions are `t₀ < t₁ < …`, then
`zlist n = [t₀ - 0, t₁ - 1, …]`, and `tᵣ - r` is the number of zeros
below the `r`-th `1`-bit. -/
def zlist (n : ℕ) : List ℕ := (n - 1).bitIndices.mapIdx (fun r t => t - r)

/-- De Vlieger's closed form: `b n = ∏ z ∈ zlist n, q z`. -/
noncomputable def b (n : ℕ) : ℕ := ((zlist n).map q).prod

/-- Reconstruction sum with offset: `Soff d [z₀, z₁, …] =
2^(z₀+d) + 2^(z₁+1+d) + …`. For a nondecreasing list `L`,
`Soff 0 L + 1` is the index `m` with `zlist m = L`. -/
def Soff : ℕ → List ℕ → ℕ
  | _, [] => 0
  | d, a :: L => 2 ^ (a + d) + Soff (d + 1) L

/-- `S L = Soff 0 L`. -/
def S (L : List ℕ) : ℕ := Soff 0 L

/-! ## The multipliers `q i` -/

theorem q_prime (i : ℕ) : Nat.Prime (q i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem q_pos (i : ℕ) : 0 < q i := (q_prime i).pos

theorem q_zero : q 0 = 2 := by
  simp [q, Nat.nth_prime_zero_eq_two]

theorem q_strictMono : StrictMono q := by
  apply StrictMono.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
  apply strictMono_nat_of_lt_succ
  intro i
  have h1 : 0 < 2 ^ i := pow_pos (by norm_num) i
  have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  omega

theorem q_inj : Function.Injective q := q_strictMono.injective

/-! ## Auxiliary list lemmas -/

theorem get_mapIdx' {L : List ℕ} {f : ℕ → ℕ → ℕ} (i : Fin (L.mapIdx f).length) :
    (L.mapIdx f).get i = f i.val (L.get ⟨i.val, by simpa using i.isLt⟩) := by
  simp [List.mapIdx_eq_ofFn]

/-- In a strictly increasing list of naturals, entries grow at least as
fast as their index. -/
theorem get_gap {L : List ℕ} (hL : L.SortedLT) {x y : ℕ}
    (hx : x < L.length) (hy : y < L.length) (h : x ≤ y) :
    L.get ⟨x, hx⟩ + (y - x) ≤ L.get ⟨y, hy⟩ := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hlt : L.get ⟨m, by omega⟩ < L.get ⟨m + 1, hy⟩ :=
      hL (by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have := ih (by omega)
    omega

theorem get_ge_index {L : List ℕ} (hL : L.SortedLT) {i : ℕ} (hi : i < L.length) :
    i ≤ L.get ⟨i, hi⟩ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · exact Nat.zero_le _
  · have h := get_gap hL (by omega : 0 < L.length) hi (Nat.zero_le i)
    omega

theorem zlist_sortedLE (n : ℕ) : (zlist n).SortedLE := by
  rw [List.sortedLE_iff_monotone_get]
  intro x y hxy
  have hval : x.val ≤ y.val := hxy
  have hgx : (zlist n).get x =
      (n - 1).bitIndices.get ⟨x.val, by simpa [zlist] using x.isLt⟩ - x.val :=
    get_mapIdx' _
  have hgy : (zlist n).get y =
      (n - 1).bitIndices.get ⟨y.val, by simpa [zlist] using y.isLt⟩ - y.val :=
    get_mapIdx' _
  rw [hgx, hgy]
  have h := get_gap (Nat.bitIndices_sorted (n := n - 1))
    (by simpa [zlist] using x.isLt)
    (by simpa [zlist] using y.isLt) hval
  omega

theorem zlist_length (n : ℕ) : (zlist n).length = (n - 1).bitIndices.length := by
  simp [zlist]

/-! ## The reconstruction sum `S` -/

theorem Soff_append (d : ℕ) (L₁ L₂ : List ℕ) :
    Soff d (L₁ ++ L₂) = Soff d L₁ + Soff (d + L₁.length) L₂ := by
  induction L₁ generalizing d with
  | nil => simp [Soff]
  | cons a L₁ ih =>
    simp only [cons_append, Soff, length_cons]
    rw [ih]
    rw [show d + (L₁.length + 1) = d + 1 + L₁.length by omega]
    ring

theorem Soff_succ (d : ℕ) (L : List ℕ) : Soff (d + 1) L = 2 * Soff d L := by
  induction L generalizing d with
  | nil => simp [Soff]
  | cons a L ih =>
    simp only [Soff]
    rw [ih (d + 1), show a + (d + 1) = (a + d) + 1 by omega, pow_succ]
    ring

theorem Soff_eq_sum (d : ℕ) (L : List ℕ) :
    Soff d L = ((L.mapIdx (fun r z => z + (r + d))).map (fun t => 2 ^ t)).sum := by
  induction L generalizing d with
  | nil => simp [Soff]
  | cons a L ih =>
    simp only [Soff, List.mapIdx_cons, List.map_cons, List.sum_cons, zero_add]
    rw [ih (d + 1)]
    rw [show (fun r z => z + (r + (d + 1))) = (fun i z => z + (i + 1 + d)) from
      by funext r z; omega]

/-- The bit positions `zᵣ + r` of a nondecreasing list `L` are strictly
increasing. -/
theorem mapIdx_add_sortedLT {L : List ℕ} (hL : L.SortedLE) :
    (L.mapIdx (fun r z => z + r)).SortedLT := by
  intro x y hxy
  have hval : x.val < y.val := hxy
  rw [get_mapIdx', get_mapIdx']
  have hmono : L.get ⟨x.val, by simpa using x.isLt⟩ ≤
      L.get ⟨y.val, by simpa using y.isLt⟩ :=
    hL.monotone_get (by exact Fin.mk_le_mk.mpr hval.le)
  omega

/-- Reconstruction: for nondecreasing `L`, the index `S L + 1` has
zero-count list exactly `L`. -/
theorem zlist_S_succ {L : List ℕ} (hL : L.SortedLE) : zlist (S L + 1) = L := by
  have hbit : (S L).bitIndices = L.mapIdx (fun r z => z + r) := by
    have h := Nat.bitIndices_sum_map_two_pow (mapIdx_add_sortedLT hL)
    have hS : S L = ((L.mapIdx (fun r z => z + r)).map (fun t => 2 ^ t)).sum := by
      rw [S, Soff_eq_sum,
        show (fun r z => z + (r + 0)) = (fun r z => z + r) from by funext r z; simp]
    rw [hS]
    exact h
  show ((S L + 1 - 1).bitIndices.mapIdx (fun r t => t - r)) = L
  rw [show S L + 1 - 1 = S L by omega, hbit]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- `S (zlist n) = n - 1`: reconstruction recovers `n`. -/
theorem S_zlist (n : ℕ) : S (zlist n) = n - 1 := by
  have hcomp : (zlist n).mapIdx (fun r z => z + r) = (n - 1).bitIndices := by
    apply List.ext_getElem (by simp [zlist])
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    have hi : i < (n - 1).bitIndices.length := h2
    have hzi : (zlist n)[i]'(by simpa [zlist] using hi) =
        (n - 1).bitIndices[i]'hi - i := by
      simp [zlist]
    rw [hzi]
    have hge : i ≤ (n - 1).bitIndices.get ⟨i, hi⟩ :=
      get_ge_index Nat.bitIndices_sorted hi
    have : (n - 1).bitIndices[i]'hi = (n - 1).bitIndices.get ⟨i, hi⟩ := rfl
    omega
  rw [S, Soff_eq_sum]
  have hfun : (fun r z => z + (r + 0)) = (fun r z => z + r) := by
    funext r z; simp
  rw [hfun, hcomp]
  exact Nat.sum_map_two_pow_bitIndices (n - 1)

/-! ## Factorisation of `b` and injectivity -/

theorem prod_map_q_pos (L : List ℕ) : 0 < (L.map q).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact q_pos y

theorem b_pos (n : ℕ) : 0 < b n := prod_map_q_pos _

/-- The exponent of `q i` in `b n` is the count of `i` in `zlist n`:
this is De Vlieger's `c i`. -/
theorem factorization_prod_map_q (L : List ℕ) (i : ℕ) :
    ((L.map q).prod).factorization (q i) = L.count i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons,
      Nat.factorization_mul (q_pos a).ne' (prod_map_q_pos L).ne',
      add_apply, ih, Nat.Prime.factorization (q_prime a),
      Finsupp.single_apply, List.count_cons]
    by_cases h : a = i
    · subst h; simp; omega
    · simp [h,
        show q i ≠ q a from fun he => h (q_inj he.symm)]

theorem factorization_b (n i : ℕ) : (b n).factorization (q i) = (zlist n).count i :=
  factorization_prod_map_q _ _

/-- `b` is injective on positive indices. -/
theorem b_inj {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : b n = b m) : n = m := by
  have hcount : ∀ i, (zlist n).count i = (zlist m).count i := by
    intro i
    rw [← factorization_b n i, ← factorization_b m i, h]
  have hperm : zlist n ~ zlist m := List.perm_iff_count.mpr hcount
  have hz : zlist n = zlist m :=
    hperm.eq_of_sortedLE (zlist_sortedLE n) (zlist_sortedLE m)
  have hS : n - 1 = m - 1 := by rw [← S_zlist n, ← S_zlist m, hz]
  omega

/-! ## One step of the recursion (Lemma 2 of the paper) -/

theorem bitIndices_add_two_pow {x j : ℕ} (hx : x < 2 ^ j) :
    (x + 2 ^ j).bitIndices = x.bitIndices ++ [j] := by
  have hsorted : (x.bitIndices ++ [j]).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨Nat.bitIndices_sorted.pairwise, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    have hle : 2 ^ a ≤ x := Nat.two_pow_le_of_mem_bitIndices ha
    by_contra hlt
    push Not at hlt
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  have hsum : ((x.bitIndices ++ [j]).map (fun t => 2 ^ t)).sum = x + 2 ^ j := by
    simp [Nat.sum_map_two_pow_bitIndices]
  have h := Nat.bitIndices_sum_map_two_pow hsorted
  rw [hsum] at h
  exact h

theorem bitIndices_two_pow_sub_one (j : ℕ) :
    (2 ^ j - 1).bitIndices = List.range j := by
  have hsum : ((List.range j).map (fun t => 2 ^ t)).sum = 2 ^ j - 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [pow_succ]
      have : 0 < 2 ^ j := pow_pos (by norm_num) j
      omega
  have hsorted : (List.range j).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    exact List.pairwise_lt_range
  have h := Nat.bitIndices_sum_map_two_pow hsorted
  rw [hsum] at h
  exact h

theorem b_two_pow (j : ℕ) : b (2 ^ j) = 2 ^ j := by
  have hz : zlist (2 ^ j) = List.replicate j 0 := by
    unfold zlist
    rw [bitIndices_two_pow_sub_one]
    rw [List.mapIdx_eq_ofFn]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [b, hz, List.map_replicate, q_zero, List.prod_replicate]

/-- If `n = 2^j + k` with `0 < k < 2^j` and `s = (zlist k).length`, then
`b n = q (j - s) * b k`. -/
theorem b_step {j k : ℕ} (hk : 0 < k) (hkj : k < 2 ^ j) :
    b (2 ^ j + k) = q (j - (zlist k).length) * b k := by
  have hbit : (2 ^ j + k - 1).bitIndices = (k - 1).bitIndices ++ [j] := by
    have h1 : 2 ^ j + k - 1 = (k - 1) + 2 ^ j := by
      have : 0 < 2 ^ j := pow_pos (by norm_num) j
      omega
    rw [h1]
    exact bitIndices_add_two_pow (by omega)
  have hz : zlist (2 ^ j + k) = zlist k ++ [j - (zlist k).length] := by
    show ((2 ^ j + k - 1).bitIndices.mapIdx (fun r t => t - r)) = _
    rw [hbit, List.mapIdx_append_one]
    simp [zlist]
  rw [b, hz, List.map_append, List.prod_append]
  simp [b, mul_comm]

theorem sum_range_two_pow' (j : ℕ) : ∑ e ∈ Finset.range j, 2 ^ e = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 0 < 2 ^ j := pow_pos (by norm_num) j
    omega

theorem filter_append_filter_not_perm (p : ℕ → Prop) [DecidablePred p]
    (L : List ℕ) : L.filter p ++ L.filter (fun z => ¬ p z) ~ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a
    · have e1 : (a :: L).filter p = a :: L.filter p := by simp [h]
      have e2 : (a :: L).filter (fun z => ¬ p z) = L.filter (fun z => ¬ p z) := by
        simp [h]
      rw [e1, e2]
      exact List.Perm.cons a ih
    · have e1 : (a :: L).filter p = L.filter p := by simp [h]
      have e2 : (a :: L).filter (fun z => ¬ p z) =
          a :: L.filter (fun z => ¬ p z) := by simp [h]
      rw [e1, e2]
      exact List.perm_middle.trans (List.Perm.cons a ih)

/-! ## Insertion: smaller multipliers are already used -/

/-- Inserting `i` into the zero-count list of `k` gives an index `m`
with `b m = q i * b k`; if moreover `k < 2^j` and `i < j - (zlist k).length`
then `m < 2^j + k`, i.e. the value `q i * b k` is already used before
index `2^j + k`. -/
theorem insertion {k j i : ℕ} (hk : 1 ≤ k) (hkj : k < 2 ^ j)
    (hi : i < j - (zlist k).length) :
    ∃ m, 1 ≤ m ∧ m < 2 ^ j + k ∧ b m = q i * b k := by
  set L := zlist k with hLdef
  set L₁ := L.filter (· ≤ i) with hL₁
  set L₂ := L.filter (fun z => ¬ z ≤ i) with hL₂
  set L' := L₁ ++ i :: L₂ with hL'
  have hLsorted : L.SortedLE := zlist_sortedLE k
  have hL₁sorted : L₁.SortedLE :=
    (hLsorted.pairwise.sublist List.filter_sublist).sortedLE
  have hL₂sorted : L₂.SortedLE :=
    (hLsorted.pairwise.sublist List.filter_sublist).sortedLE
  have hL'pairwise : L'.Pairwise (· ≤ ·) := by
    rw [hL', List.pairwise_append]
    refine ⟨hL₁sorted.pairwise, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hL₂sorted.pairwise⟩
      intro z hz
      have : ¬ z ≤ i := by simpa using (List.mem_filter.mp hz).2
      omega
    · intro a ha z hz
      have hai : a ≤ i := by simpa using (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hai
      · have : ¬ z ≤ i := by simpa using (List.mem_filter.mp hz).2
        omega
  have hL'sorted : L'.SortedLE := hL'pairwise.sortedLE
  have hperm' : L' ~ i :: L := by
    rw [hL']
    have h1 : L₁ ++ L₂ ~ L := filter_append_filter_not_perm _ _
    exact (List.perm_middle).trans (List.Perm.cons i h1)
  have hLL : L = L₁ ++ L₂ := by
    apply List.Perm.eq_of_sortedLE hLsorted _ (filter_append_filter_not_perm _ _).symm
    rw [List.sortedLE_iff_pairwise, List.pairwise_append]
    refine ⟨hL₁sorted.pairwise, hL₂sorted.pairwise, ?_⟩
    intro a ha z hz
    have hai : a ≤ i := by simpa using (List.mem_filter.mp ha).2
    have hzi : ¬ z ≤ i := by simpa using (List.mem_filter.mp hz).2
    omega
  refine ⟨S L' + 1, by omega, ?_, ?_⟩
  · -- bound: S L' < 2^j + k - 1
    have hSL : S L = k - 1 := S_zlist k
    set u := L₁.length with hu
    have hS' : S L' = S L + 2 ^ (i + u) + Soff u L₂ := by
      have e1 : S L' = S L₁ + (2 ^ (i + u) + Soff (u + 1) L₂) := by
        rw [hL', S, Soff_append]
        congr 1
        rw [show 0 + L₁.length = u by omega]
        simp only [Soff]
      have e2 : S L = S L₁ + Soff u L₂ := by
        conv_lhs => rw [hLL]
        rw [S, Soff_append, show 0 + L₁.length = u by omega]
        rfl
      rw [e1, e2, Soff_succ]
      ring
    have hu_le : u ≤ L.length := by
      rw [hLL, List.length_append]
      omega
    have hiu : i + u < j := by
      have hs : (zlist k).length = L.length := rfl
      omega
    -- the exponents appearing in `Soff u L₂`, together with `i + u`,
    -- are distinct numbers `< j`
    set E := (L₂.mapIdx (fun r z => z + (r + u))).toFinset with hE
    have hEnodup : (L₂.mapIdx (fun r z => z + (r + u))).Nodup := by
      have hsorted : (L₂.mapIdx (fun r z => z + (r + u))).SortedLT := by
        intro x y hxy
        have hval : x.val < y.val := hxy
        rw [get_mapIdx', get_mapIdx']
        have hmono : L₂.get ⟨x.val, by simpa using x.isLt⟩ ≤
            L₂.get ⟨y.val, by simpa using y.isLt⟩ :=
          hL₂sorted.monotone_get (by exact Fin.mk_le_mk.mpr hval.le)
        omega
      exact hsorted.pairwise.nodup
    have hexp_lt : ∀ e ∈ E, e < j := by
      intro e he
      rw [hE, List.mem_toFinset, List.mapIdx_eq_ofFn] at he
      obtain ⟨r, hr⟩ := List.mem_ofFn.mp he
      have hrL : r.val < L₂.length := r.isLt
      have hlenL : L.length = L₁.length + L₂.length := by
        rw [hLL, List.length_append]
      have hidx : u + r.val < L.length := by omega
      have hidx' : u + r.val < (k - 1).bitIndices.length := by
        rw [← zlist_length]
        exact hidx
      set t := (k - 1).bitIndices.get ⟨u + r.val, hidx'⟩ with ht
      have hgetL : L[u + r.val]'hidx = L₂[r.val]'hrL := by
        simp [hLL, hu]
      have hzget : L[u + r.val]'hidx = t - (u + r.val) := by
        simp [hLdef, zlist, ht]
      have hge : u + r.val ≤ t := get_ge_index Nat.bitIndices_sorted _
      have htmem : t ∈ (k - 1).bitIndices := List.get_mem _ _
      have htle : 2 ^ t ≤ k - 1 := Nat.two_pow_le_of_mem_bitIndices htmem
      have ht_lt : t < j := by
        by_contra hcon
        push Not at hcon
        have hpow : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hcon
        omega
      have hr' : L₂[r.val]'hrL + (r.val + u) = e := hr
      omega
    have hiu_notin : i + u ∉ E := by
      intro hmem
      rw [hE, List.mem_toFinset, List.mapIdx_eq_ofFn] at hmem
      obtain ⟨r, hr⟩ := List.mem_ofFn.mp hmem
      have hz : L₂.get r ∈ L₂ := List.get_mem _ _
      have hzi : ¬ L₂.get r ≤ i := by simpa using (List.mem_filter.mp hz).2
      omega
    have hsumE : Soff u L₂ = ∑ e ∈ E, 2 ^ e := by
      rw [Soff_eq_sum, hE]
      rw [Finset.sum, List.toFinset_val, hEnodup.dedup]
      simp [Multiset.map_coe, Multiset.sum_coe]
    have hbound : 2 ^ (i + u) + Soff u L₂ < 2 ^ j := by
      rw [hsumE, ← Finset.sum_insert hiu_notin]
      have hsub : insert (i + u) E ⊆ Finset.range j := by
        intro e he
        rw [Finset.mem_insert] at he
        rw [Finset.mem_range]
        rcases he with rfl | he
        · exact hiu
        · exact hexp_lt e he
      have hgeom : ∑ e ∈ Finset.range j, 2 ^ e = 2 ^ j - 1 :=
        sum_range_two_pow' j
      have hle : ∑ e ∈ insert (i + u) E, 2 ^ e ≤
          ∑ e ∈ Finset.range j, 2 ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun e _ _ => Nat.zero_le _)
      rw [hgeom] at hle
      have : 0 < 2 ^ j := pow_pos (by norm_num) j
      omega
    omega
  · -- b (S L' + 1) = q i * b k
    rw [b, zlist_S_succ hL'sorted]
    have hprod : (L'.map q).prod = ((i :: L).map q).prod :=
      (hperm'.map q).prod_eq
    rw [hprod]
    simp [b, hLdef]

/-! ## The greedy rule and the main theorem -/

/-- The greedy rule defining A374717. -/
def GreedyRule (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n →
    ((∃ j, n = 2 ^ j) ∧ a n = n) ∨
    ((∀ j, n ≠ 2 ^ j) ∧ ∃ i,
      a n = q i * a (n - 2 ^ (Nat.log 2 n)) ∧
      (∀ i' < i, ∃ m, 1 ≤ m ∧ m < n ∧
        q i' * a (n - 2 ^ (Nat.log 2 n)) = a m) ∧
      ∀ m, 1 ≤ m → m < n → a n ≠ a m)

/-- De Vlieger's closed form satisfies the greedy rule. -/
theorem b_greedy : GreedyRule b := by
  intro n hn
  by_cases hpow : ∃ j, n = 2 ^ j
  · obtain ⟨j, rfl⟩ := hpow
    exact Or.inl ⟨⟨j, rfl⟩, b_two_pow j⟩
  · right
    push Not at hpow
    set j := Nat.log 2 n with hj
    set k := n - 2 ^ j with hk
    have h2j_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hk_pos : 0 < k := by
      rw [hk]
      have : n ≠ 2 ^ j := hpow j
      omega
    have hk_lt : k < 2 ^ j := by
      rw [pow_succ] at hn_lt
      omega
    have hnk : n = 2 ^ j + k := by omega
    refine ⟨hpow, j - (zlist k).length, ?_, ?_, ?_⟩
    · conv_lhs => rw [hnk]
      exact b_step hk_pos hk_lt
    · intro i' hi'
      obtain ⟨m, hm1, hm2, hm3⟩ := insertion hk_pos hk_lt hi'
      exact ⟨m, hm1, by omega, hm3.symm⟩
    · intro m hm1 hmn hEq
      have : n = m := b_inj hn hm1 hEq
      omega

/-- Any sequence satisfying the greedy rule equals the closed form. -/
theorem eq_of_greedy {a : ℕ → ℕ} (ha : GreedyRule a) :
    ∀ n, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases ha n hn with ⟨⟨j, rfl⟩, h⟩ | ⟨hpow, i, hai, hsmall, hnovel⟩
    · rw [h, b_two_pow]
    · set j := Nat.log 2 n with hj
      set k := n - 2 ^ j with hk
      have h2j_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hn_lt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hk_pos : 0 < k := by
        rw [hk]
        have : n ≠ 2 ^ j := hpow j
        omega
      have hk_lt : k < 2 ^ j := by
        rw [pow_succ] at hn_lt
        omega
      have hnk : n = 2 ^ j + k := by omega
      have hk_n : k < n := by
        have : 0 < 2 ^ j := pow_pos (by norm_num) j
        omega
      have hai' : a n = q i * a k := hai
      have hsmall' : ∀ i' < i, ∃ m, 1 ≤ m ∧ m < n ∧ q i' * a k = a m :=
        hsmall
      have hak : a k = b k := ih k hk_n hk_pos
      have hbn : b n = q (j - (zlist k).length) * b k := by
        conv_lhs => rw [hnk]
        exact b_step hk_pos hk_lt
      have hi_eq : i = j - (zlist k).length := by
        rcases lt_trichotomy i (j - (zlist k).length) with h | h | h
        · exfalso
          obtain ⟨m, hm1, hm2, hm3⟩ := insertion hk_pos hk_lt h
          apply hnovel m hm1 (by omega)
          rw [hai', hak, ← hm3]
          exact (ih m (by omega) hm1).symm
        · exact h
        · exfalso
          obtain ⟨m, hm1, hm2, hm3⟩ := hsmall' _ h
          have hbm : b n = b m := by
            rw [hbn, ← hak, hm3]
            exact ih m hm2 hm1
          have : n = m := b_inj hn hm1 hbm
          omega
      rw [hai', hak, hi_eq, hbn]

/-- Existence of a sequence satisfying the greedy rule, given by the
closed form. -/
theorem exists_greedy : ∃ a, GreedyRule a := ⟨b, b_greedy⟩

/-- Main theorem: the A374717 sequence (any sequence satisfying the
greedy rule) equals De Vlieger's closed form
`b n = ∏ z ∈ zlist n, q z`, where the exponent of `q i` is the number
of `1`-bits of `n - 1` with exactly `i` zeros to their right. -/
theorem main {a : ℕ → ℕ} (ha : GreedyRule a) (n : ℕ) (hn : 1 ≤ n) :
    a n = ((zlist n).map q).prod :=
  eq_of_greedy ha n hn

#print axioms main
#print axioms exists_greedy
#print axioms b_greedy

end A374717
