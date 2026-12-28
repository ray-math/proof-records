import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 7), (5, true, 7), (14, true, 7), (21, true, 13), (36, true, 6), (96, true, 13), (127, true, 13), (178, true, 13), (263, true, 1), (266, true, 7), (277, true, 1), (320, true, 1), (323, true, 7), (334, true, 1), (404, true, 1), (409, true, 7), (426, true, 1), (662, true, 13), (663, true, 13), (664, true, 7), (665, true, 7), (666, true, 13), (803, true, 6), (823, true, 1), (824, true, 7), (825, true, 1), (834, true, 1), (835, true, 7), (836, true, 1), (845, true, 1), (846, true, 7), (847, true, 1), (850, true, 1), (851, true, 6), (958, true, 6), (2379, false, 7), (2380, false, 14), (2381, false, 60)]
    [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1272, false, 5), (1284, false, 6), (1285, false, 6), (1316, false, 6), (1317, false, 6), (1348, false, 6), (1349, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 7), (5, true, 40), (14, true, 40), (21, true, 43), (36, true, 36), (46, true, 36), (86, true, 36), (97, true, 7), (117, true, 33), (129, true, 10), (141, true, 3), (156, true, 3), (163, true, 36), (170, true, 3), (179, true, 10), (200, true, 33), (221, true, 1), (226, true, 33), (239, true, 33), (248, true, 36), (263, true, 1), (267, true, 4), (277, true, 1), (283, true, 30), (296, true, 33), (305, true, 33), (319, true, 4), (326, true, 7), (333, true, 4), (343, true, 33), (348, true, 3), (365, true, 33), (373, true, 3), (380, true, 36), (395, true, 3), (403, true, 4), (410, true, 7), (425, true, 4), (662, true, 7), (663, true, 10), (664, true, 43), (665, true, 40), (666, true, 40), (669, true, 1), (801, true, 30), (803, true, 3), (808, true, 3), (816, true, 3), (819, true, 3), (821, true, 6), (824, true, 3), (830, true, 3), (832, true, 3), (834, true, 3), (835, true, 6), (836, true, 3), (838, true, 3), (839, true, 3), (841, true, 3), (842, true, 3), (843, true, 6), (844, true, 3), (845, true, 3), (846, true, 6), (847, true, 3), (850, true, 3), (851, true, 3), (976, true, 3), (982, true, 3), (2379, false, 214), (2380, false, 308), (2382, false, 84), (2383, false, 34)]
    [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1284, false, 3), (1288, false, 3), (1316, false, 3)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
