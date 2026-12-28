import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 12). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 13), (36, true, 4), (46, true, 4), (47, true, 4), (56, true, 3), (86, true, 1), (92, true, 10), (117, true, 1), (123, true, 10), (152, true, 6), (163, true, 1), (170, true, 10), (195, true, 6), (203, true, 6), (205, true, 10), (208, true, 3), (209, true, 7), (210, true, 2), (213, true, 6), (217, true, 7), (229, true, 1), (241, true, 6), (244, true, 11), (248, true, 11), (258, true, 11), (267, true, 1), (286, true, 1), (298, true, 6), (301, true, 11), (305, true, 11), (315, true, 11), (324, true, 1), (345, true, 3), (346, true, 3), (349, true, 1), (357, true, 6), (368, true, 12), (373, true, 11), (385, true, 17), (395, true, 11), (410, true, 1), (423, true, 6), (478, true, 3), (662, true, 13), (663, true, 13), (664, true, 8), (665, true, 14), (666, true, 14), (667, true, 3), (696, true, 10), (800, true, 1), (2379, false, 31), (2380, true, 4), (2381, true, 8), (2382, false, 66), (2383, false, 33), (2384, true, 13), (2385, false, 50)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (21, true, 4), (36, true, 6), (46, true, 6), (54, true, 6), (97, true, 2), (128, true, 2), (153, true, 6), (179, true, 2), (195, true, 6), (203, true, 6), (209, true, 4), (211, true, 2), (213, true, 6), (217, true, 6), (220, true, 2), (241, true, 6), (263, true, 2), (267, true, 2), (277, true, 2), (298, true, 6), (320, true, 2), (324, true, 2), (334, true, 2), (345, true, 6), (357, true, 6), (368, true, 12), (380, true, 6), (404, true, 2), (411, true, 2), (423, true, 8), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 8), (665, true, 2), (666, true, 8), (667, true, 6), (669, true, 2), (2380, true, 6), (2381, true, 2), (2383, false, 34), (2384, true, 6), (2385, true, 6), (2386, false, 22)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
