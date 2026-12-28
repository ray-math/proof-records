import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 14). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 19), (21, true, 5), (36, true, 14), (39, true, 5), (46, true, 14), (66, true, 14), (69, true, 14), (97, true, 5), (129, true, 5), (153, true, 14), (182, true, 5), (195, true, 14), (211, true, 14), (216, true, 5), (217, true, 9), (220, true, 5), (264, true, 5), (267, true, 4), (271, true, 1), (278, true, 5), (319, true, 1), (321, true, 4), (328, true, 5), (335, true, 5), (365, true, 14), (403, true, 2), (406, true, 3), (410, true, 5), (423, true, 4), (425, true, 1), (478, true, 7), (662, true, 19), (663, true, 19), (664, true, 19), (665, true, 5), (666, true, 19), (667, true, 14), (669, true, 5), (2351, true, 14), (2353, true, 14), (2354, true, 5), (2355, true, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (5, true, 4), (21, true, 4), (36, true, 6), (39, true, 4), (47, true, 6), (53, true, 6), (66, true, 6), (69, true, 6), (97, true, 4), (128, true, 4), (151, true, 6), (179, true, 2), (180, true, 2), (195, true, 6), (211, true, 6), (217, true, 6), (221, true, 4), (263, true, 4), (270, true, 4), (277, true, 4), (320, true, 4), (327, true, 4), (332, true, 2), (334, true, 2), (365, true, 6), (407, true, 4), (415, true, 4), (426, true, 2), (429, true, 2), (478, true, 3), (662, true, 10), (663, true, 4), (664, true, 10), (665, true, 10), (666, true, 10), (667, true, 6), (669, true, 4), (2349, false, 4), (2351, true, 6), (2352, true, 6), (2354, false, 38)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
