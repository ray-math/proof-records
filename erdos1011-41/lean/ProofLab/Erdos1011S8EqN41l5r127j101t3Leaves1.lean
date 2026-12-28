import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 1). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (5, true, 11), (14, true, 11), (21, true, 12), (36, true, 10), (46, true, 10), (88, true, 10), (97, true, 2), (117, true, 9), (129, true, 3), (141, true, 1), (156, true, 1), (163, true, 10), (170, true, 1), (179, true, 3), (200, true, 9), (226, true, 9), (239, true, 9), (248, true, 10), (267, true, 1), (283, true, 8), (296, true, 9), (307, true, 9), (319, true, 1), (326, true, 2), (333, true, 1), (343, true, 9), (348, true, 1), (365, true, 9), (373, true, 1), (384, true, 10), (395, true, 1), (403, true, 1), (410, true, 2), (425, true, 1), (662, true, 2), (663, true, 3), (664, true, 12), (665, true, 11), (666, true, 11), (801, true, 8), (803, true, 1), (808, true, 1), (816, true, 1), (819, true, 1), (821, true, 2), (824, true, 1), (830, true, 1), (832, true, 1), (834, true, 1), (835, true, 2), (836, true, 1), (838, true, 1), (839, true, 1), (841, true, 1), (842, true, 1), (843, true, 2), (844, true, 1), (845, true, 1), (846, true, 2), (847, true, 1), (850, true, 1), (851, true, 1), (976, true, 1), (982, true, 1), (2379, false, 30), (2380, false, 93), (2381, false, 44), (2383, true, 1), (2384, false, 10)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (5, true, 6), (14, true, 6), (21, true, 5), (36, true, 5), (46, true, 5), (86, true, 5), (92, true, 2), (117, true, 4), (122, true, 2), (128, true, 1), (142, true, 1), (156, true, 1), (163, true, 5), (170, true, 3), (180, true, 1), (200, true, 4), (226, true, 4), (239, true, 4), (250, true, 5), (258, true, 1), (283, true, 3), (296, true, 4), (307, true, 4), (313, true, 1), (319, true, 1), (324, true, 1), (333, true, 1), (343, true, 4), (349, true, 1), (365, true, 4), (373, true, 1), (384, true, 5), (395, true, 2), (403, true, 1), (411, true, 1), (425, true, 1), (662, true, 2), (663, true, 3), (664, true, 7), (665, true, 6), (666, true, 6), (801, true, 3), (803, true, 1), (808, true, 1), (816, true, 1), (819, true, 1), (821, true, 2), (822, true, 1), (830, true, 1), (832, true, 1), (833, true, 1), (834, true, 1), (835, true, 1), (836, true, 1), (838, true, 1), (839, true, 1), (841, true, 1), (842, true, 1), (843, true, 2), (844, true, 2), (845, true, 1), (846, true, 1), (847, true, 1), (877, true, 1), (878, true, 1), (976, true, 1), (982, true, 1), (2379, false, 15), (2380, false, 48), (2381, false, 25), (2382, true, 2), (2383, true, 1), (2385, false, 9)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
