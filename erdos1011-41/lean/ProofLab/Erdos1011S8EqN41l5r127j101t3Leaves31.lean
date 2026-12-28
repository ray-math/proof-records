import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 31). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 5), (21, true, 2), (30, true, 4), (36, true, 4), (47, true, 4), (53, true, 4), (98, true, 1), (128, true, 1), (152, true, 4), (180, true, 1), (195, true, 4), (203, true, 4), (209, true, 3), (211, true, 1), (213, true, 4), (217, true, 4), (220, true, 1), (241, true, 4), (262, true, 1), (269, true, 1), (276, true, 1), (298, true, 4), (320, true, 1), (324, true, 1), (332, true, 1), (346, true, 4), (357, true, 4), (368, true, 8), (380, true, 4), (402, true, 1), (411, true, 1), (426, true, 5), (478, true, 2), (662, true, 5), (663, true, 5), (664, true, 1), (665, true, 5), (666, true, 5), (667, true, 4), (669, true, 1), (2380, true, 4), (2381, true, 1), (2382, true, 4), (2383, false, 9), (2384, false, 18), (2385, false, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 14), (21, true, 26), (36, true, 12), (39, true, 12), (47, true, 12), (98, true, 26), (119, true, 12), (128, true, 14), (142, true, 12), (157, true, 12), (160, true, 12), (171, true, 12), (181, true, 26), (205, true, 2), (231, true, 2), (246, true, 2), (248, true, 2), (260, true, 2), (262, true, 6), (269, true, 20), (275, true, 6), (286, true, 8), (298, true, 3), (301, true, 8), (308, true, 14), (315, true, 8), (324, true, 14), (332, true, 3), (349, true, 14), (357, true, 3), (368, true, 3), (374, true, 14), (385, true, 14), (393, true, 14), (402, true, 6), (413, true, 20), (423, true, 6), (662, true, 26), (663, true, 14), (664, true, 14), (665, true, 20), (666, true, 14), (670, true, 2), (803, true, 6), (823, true, 6), (824, true, 18), (825, true, 6), (828, true, 6), (830, true, 3), (831, true, 6), (832, true, 12), (833, true, 6), (835, true, 12), (836, true, 3), (839, true, 12), (840, true, 3), (841, true, 3), (842, true, 12), (843, true, 12), (844, true, 12), (845, true, 6), (846, true, 18), (847, true, 6), (850, true, 3), (851, true, 6), (856, true, 3), (958, true, 3), (963, true, 6), (964, true, 3), (2379, false, 16), (2380, true, 6), (2381, true, 12), (2383, false, 104), (2384, false, 36), (2385, true, 8), (2386, false, 106), (2387, false, 76)]
    [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1284, false, 6), (1285, false, 6), (1316, false, 6)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
