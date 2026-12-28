import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 15). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 19), (5, true, 3), (21, true, 3), (36, true, 8), (39, true, 3), (47, true, 8), (66, true, 8), (69, true, 8), (91, true, 8), (97, true, 3), (123, true, 8), (128, true, 3), (153, true, 8), (168, true, 8), (179, true, 1), (180, true, 2), (195, true, 8), (206, true, 8), (211, true, 8), (216, true, 8), (220, true, 3), (246, true, 8), (250, true, 8), (256, true, 8), (262, true, 3), (267, true, 3), (276, true, 3), (301, true, 8), (307, true, 8), (315, true, 8), (321, true, 3), (324, true, 3), (335, true, 3), (365, true, 8), (374, true, 8), (385, true, 8), (396, true, 8), (402, true, 2), (407, true, 1), (410, true, 3), (423, true, 2), (429, true, 1), (478, true, 4), (662, true, 19), (663, true, 19), (664, true, 19), (665, true, 11), (666, true, 19), (667, true, 8), (669, true, 3), (696, true, 8), (2349, false, 27), (2350, true, 8), (2351, true, 8), (2352, true, 8), (2353, false, 48), (2354, true, 16), (2355, false, 26)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 19), (21, true, 5), (36, true, 14), (39, true, 5), (47, true, 14), (66, true, 14), (69, true, 14), (98, true, 5), (128, true, 5), (153, true, 14), (180, true, 5), (195, true, 14), (211, true, 14), (216, true, 5), (217, true, 9), (220, true, 5), (262, true, 1), (264, true, 4), (271, true, 5), (275, true, 2), (276, true, 3), (321, true, 5), (324, true, 4), (328, true, 1), (335, true, 5), (365, true, 14), (406, true, 5), (413, true, 5), (423, true, 2), (429, true, 3), (478, true, 7), (662, true, 19), (663, true, 19), (664, true, 19), (665, true, 5), (666, true, 19), (667, true, 14), (669, true, 5), (2351, true, 14), (2352, true, 14), (2354, true, 5), (2355, true, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
