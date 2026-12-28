import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 57). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 5), (5, true, 5), (21, true, 1), (36, true, 1), (46, true, 1), (88, true, 1), (92, true, 8), (122, true, 8), (128, true, 1), (142, true, 1), (156, true, 1), (163, true, 1), (170, true, 9), (180, true, 1), (250, true, 1), (258, true, 4), (313, true, 4), (320, true, 1), (324, true, 1), (334, true, 1), (349, true, 1), (373, true, 1), (384, true, 1), (393, true, 5), (404, true, 1), (411, true, 1), (426, true, 1), (662, true, 5), (663, true, 6), (664, true, 9), (665, true, 8), (666, true, 8), (803, true, 4), (821, true, 1), (822, true, 4), (833, true, 4), (834, true, 1), (835, true, 1), (836, true, 1), (839, true, 1), (842, true, 1), (843, true, 1), (844, true, 5), (845, true, 1), (846, true, 1), (847, true, 1), (877, true, 1), (878, true, 4), (928, true, 3), (976, true, 1), (2379, true, 3), (2380, false, 27), (2381, false, 23), (2382, false, 6), (2383, true, 8), (2384, true, 5)]
    [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 3), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 1), (1320, false, 3), (1348, false, 3), (1352, false, 3)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (21, true, 4), (25, true, 4), (31, true, 1), (36, true, 3), (39, true, 5), (46, true, 6), (54, true, 1), (88, true, 4), (92, true, 3), (122, true, 3), (128, true, 4), (142, true, 4), (156, true, 4), (163, true, 4), (170, true, 7), (180, true, 4), (251, true, 2), (258, true, 1), (324, true, 3), (349, true, 3), (373, true, 2), (384, true, 2), (395, true, 4), (411, true, 3), (662, true, 1), (663, true, 5), (664, true, 4), (665, true, 6), (666, true, 3), (803, true, 3), (821, true, 2), (822, true, 1), (835, true, 3), (839, true, 3), (842, true, 2), (843, true, 2), (844, true, 4), (846, true, 3), (868, true, 3), (877, true, 1), (954, true, 2), (975, true, 1), (2379, true, 2), (2380, false, 39), (2381, false, 25), (2382, true, 3), (2383, false, 9)]
    [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1261, false, 2), (1262, false, 3), (1268, false, 3), (1284, false, 3), (1292, false, 1), (1300, false, 3), (1316, false, 3), (1317, false, 3), (1318, false, 1), (1320, false, 3), (1321, false, 3), (1324, false, 2), (1325, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
