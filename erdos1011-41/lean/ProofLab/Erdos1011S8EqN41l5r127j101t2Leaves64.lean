import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 64). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (21, true, 10), (25, true, 2), (36, true, 28), (46, true, 28), (47, true, 28), (66, true, 4), (69, true, 4), (88, true, 12), (92, true, 18), (119, true, 12), (123, true, 18), (163, true, 12), (170, true, 18), (195, true, 4), (203, true, 4), (210, true, 6), (213, true, 4), (216, true, 6), (244, true, 14), (251, true, 14), (258, true, 16), (301, true, 14), (308, true, 14), (315, true, 16), (371, true, 2), (374, true, 14), (384, true, 16), (395, true, 18), (410, true, 2), (428, true, 2), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 32), (665, true, 32), (666, true, 32), (667, true, 2), (803, true, 14), (820, true, 14), (821, true, 14), (822, true, 16), (831, true, 14), (832, true, 14), (833, true, 16), (842, true, 14), (843, true, 14), (844, true, 16), (877, true, 2), (927, true, 2), (955, true, 14), (981, true, 12), (2379, true, 18), (2380, false, 164), (2381, true, 2), (2382, true, 16), (2383, true, 2), (2384, false, 114)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1260, false, 14), (1261, false, 12), (1262, false, 14), (1268, false, 14), (1270, false, 2), (1272, false, 12), (1284, false, 14), (1288, false, 14), (1300, false, 12), (1304, false, 12), (1316, false, 14), (1320, false, 14), (1332, false, 12), (1336, false, 12), (1348, false, 14), (1352, false, 14), (1364, false, 12), (1368, false, 12)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf129 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 30), (36, true, 20), (46, true, 20), (54, true, 10), (66, true, 28), (69, true, 28), (97, true, 10), (129, true, 10), (152, true, 6), (179, true, 10), (195, true, 34), (203, true, 34), (208, true, 23), (209, true, 25), (210, true, 27), (211, true, 19), (213, true, 34), (214, true, 8), (217, true, 56), (221, true, 10), (242, true, 6), (263, true, 10), (270, true, 10), (277, true, 10), (299, true, 6), (320, true, 10), (327, true, 10), (334, true, 10), (345, true, 6), (359, true, 2), (360, true, 4), (368, true, 20), (370, true, 6), (384, true, 20), (395, true, 14), (404, true, 10), (415, true, 24), (426, true, 30), (438, true, 7), (478, true, 3), (662, true, 30), (663, true, 30), (664, true, 24), (665, true, 30), (666, true, 30), (667, true, 20), (669, true, 10), (2379, true, 20), (2380, false, 34), (2381, true, 20), (2382, true, 20), (2384, true, 20), (2385, false, 206)]
    [(102, false, 14), (108, false, 14), (116, false, 14)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
