import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 58). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf116 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (21, true, 1), (31, true, 22), (36, true, 23), (46, true, 24), (66, true, 8), (69, true, 8), (88, true, 2), (92, true, 18), (96, true, 3), (122, true, 18), (128, true, 5), (142, true, 2), (156, true, 2), (163, true, 2), (170, true, 20), (180, true, 5), (195, true, 8), (203, true, 8), (211, true, 12), (213, true, 8), (215, true, 25), (229, true, 4), (231, true, 8), (251, true, 2), (258, true, 16), (266, true, 15), (286, true, 14), (301, true, 2), (308, true, 2), (313, true, 18), (324, true, 17), (349, true, 14), (371, true, 4), (373, true, 2), (384, true, 6), (393, true, 22), (409, true, 21), (428, true, 1), (429, true, 3), (438, true, 2), (662, true, 7), (663, true, 9), (664, true, 24), (665, true, 26), (666, true, 25), (667, true, 4), (773, true, 12), (776, true, 1), (803, true, 2), (821, true, 2), (822, true, 4), (824, true, 2), (828, true, 2), (831, true, 2), (832, true, 2), (833, true, 6), (835, true, 4), (839, true, 2), (842, true, 2), (843, true, 2), (844, true, 6), (846, true, 4), (850, true, 2), (869, true, 2), (954, true, 2), (955, true, 2), (956, true, 2), (2379, true, 22), (2380, false, 90), (2381, false, 133), (2382, true, 19), (2383, true, 6), (2384, false, 90)]
    [(102, false, 4), (108, false, 4), (116, false, 4), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf117 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 22), (21, true, 18), (35, true, 2), (36, true, 20), (46, true, 40), (47, true, 38), (66, true, 4), (69, true, 4), (88, true, 20), (92, true, 20), (119, true, 18), (122, true, 20), (128, true, 2), (142, true, 2), (157, true, 2), (163, true, 20), (170, true, 22), (180, true, 2), (195, true, 4), (203, true, 4), (210, true, 6), (213, true, 4), (216, true, 6), (229, true, 2), (244, true, 18), (251, true, 20), (258, true, 20), (268, true, 2), (286, true, 4), (301, true, 20), (308, true, 20), (315, true, 22), (324, true, 4), (349, true, 4), (370, true, 2), (374, true, 20), (385, true, 22), (393, true, 24), (411, true, 6), (428, true, 2), (438, true, 1), (662, true, 2), (663, true, 4), (664, true, 22), (665, true, 24), (666, true, 40), (667, true, 2), (803, true, 18), (817, true, 2), (820, true, 18), (821, true, 20), (822, true, 20), (824, true, 2), (828, true, 4), (831, true, 20), (832, true, 20), (833, true, 22), (835, true, 4), (839, true, 4), (842, true, 20), (843, true, 20), (844, true, 22), (846, true, 4), (869, true, 2), (873, true, 18), (927, true, 2), (955, true, 18), (2379, true, 22), (2380, false, 178), (2381, false, 68), (2382, true, 22), (2383, true, 20), (2385, false, 160)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 18), (1253, false, 18), (1254, false, 18), (1256, false, 18), (1260, false, 18), (1261, false, 16), (1262, false, 18), (1268, false, 18), (1272, false, 16), (1284, false, 18), (1288, false, 18), (1300, false, 16), (1304, false, 16), (1316, false, 18), (1320, false, 18), (1332, false, 16), (1336, false, 16), (1348, false, 18), (1352, false, 18), (1364, false, 16), (1368, false, 16)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
