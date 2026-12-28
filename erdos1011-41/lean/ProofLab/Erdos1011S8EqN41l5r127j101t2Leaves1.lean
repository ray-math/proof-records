import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 1). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 13), (21, true, 15), (36, true, 25), (46, true, 25), (47, true, 10), (48, true, 3), (54, true, 10), (66, true, 10), (69, true, 10), (88, true, 15), (92, true, 3), (117, true, 15), (122, true, 3), (154, true, 10), (163, true, 20), (170, true, 3), (189, true, 5), (195, true, 15), (200, true, 15), (203, true, 15), (210, true, 10), (211, true, 10), (213, true, 15), (217, true, 20), (221, true, 3), (226, true, 15), (231, true, 3), (239, true, 25), (248, true, 20), (258, true, 3), (263, true, 3), (270, true, 3), (277, true, 8), (283, true, 15), (286, true, 3), (296, true, 25), (307, true, 20), (313, true, 3), (320, true, 3), (327, true, 3), (334, true, 8), (343, true, 25), (349, true, 1), (352, true, 7), (357, true, 10), (365, true, 35), (373, true, 5), (384, true, 30), (395, true, 13), (404, true, 8), (415, true, 13), (426, true, 18), (457, true, 5), (662, true, 13), (663, true, 13), (664, true, 28), (665, true, 28), (666, true, 18), (667, true, 10), (697, true, 3), (801, true, 15), (2379, false, 25), (2380, false, 165), (2381, true, 3), (2382, false, 107), (2383, true, 10), (2384, false, 108)]
    [(102, false, 5), (108, false, 5), (116, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (5, true, 10), (14, true, 10), (21, true, 5), (36, true, 5), (46, true, 5), (86, true, 5), (92, true, 10), (117, true, 4), (122, true, 10), (128, true, 1), (142, true, 1), (156, true, 1), (163, true, 5), (170, true, 11), (180, true, 1), (250, true, 5), (258, true, 5), (307, true, 4), (313, true, 5), (319, true, 1), (324, true, 1), (333, true, 1), (349, true, 1), (373, true, 1), (384, true, 5), (395, true, 6), (403, true, 1), (411, true, 1), (425, true, 1), (662, true, 10), (663, true, 11), (664, true, 15), (665, true, 14), (666, true, 14), (803, true, 5), (821, true, 5), (822, true, 5), (832, true, 4), (833, true, 5), (834, true, 1), (835, true, 1), (836, true, 1), (839, true, 1), (842, true, 1), (843, true, 5), (844, true, 6), (845, true, 1), (846, true, 1), (847, true, 1), (877, true, 5), (878, true, 5), (976, true, 1), (982, true, 4), (2379, false, 19), (2380, false, 29), (2381, true, 10), (2382, false, 49), (2384, true, 5), (2385, false, 21)]
    [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1262, false, 5), (1268, false, 5), (1270, false, 5), (1284, false, 5), (1288, false, 5), (1316, false, 5), (1317, false, 1), (1320, false, 4), (1348, false, 4), (1352, false, 4)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
