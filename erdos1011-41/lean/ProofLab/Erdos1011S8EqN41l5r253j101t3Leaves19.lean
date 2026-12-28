import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 19). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 26), (21, true, 6), (36, true, 10), (39, true, 12), (46, true, 10), (66, true, 10), (69, true, 10), (92, true, 10), (97, true, 6), (122, true, 10), (128, true, 6), (152, true, 10), (170, true, 10), (180, true, 6), (195, true, 10), (205, true, 10), (210, true, 6), (211, true, 4), (216, true, 10), (220, true, 6), (244, true, 10), (248, true, 10), (258, true, 10), (264, true, 6), (267, true, 4), (271, true, 2), (275, true, 6), (303, true, 10), (305, true, 10), (313, true, 10), (319, true, 6), (324, true, 6), (332, true, 6), (368, true, 10), (373, true, 10), (380, true, 10), (395, true, 10), (403, true, 4), (406, true, 2), (411, true, 6), (423, true, 6), (478, true, 5), (662, true, 26), (663, true, 26), (664, true, 16), (665, true, 26), (666, true, 26), (667, true, 10), (669, true, 6), (696, true, 10), (2349, true, 10), (2350, true, 10), (2351, false, 36), (2352, false, 60), (2353, true, 10), (2354, true, 20), (2355, false, 30), (2356, false, 34)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (6, true, 18), (21, true, 8), (36, true, 18), (39, true, 8), (46, true, 18), (66, true, 18), (69, true, 18), (97, true, 8), (129, true, 8), (152, true, 18), (179, true, 8), (195, true, 18), (211, true, 18), (216, true, 8), (217, true, 10), (220, true, 8), (264, true, 8), (271, true, 8), (275, true, 8), (319, true, 8), (328, true, 8), (332, true, 8), (368, true, 18), (403, true, 2), (406, true, 2), (407, true, 4), (410, true, 2), (418, true, 6), (423, true, 8), (478, true, 9), (662, true, 26), (663, true, 26), (664, true, 8), (665, true, 26), (666, true, 26), (667, true, 18), (669, true, 8), (2349, true, 18), (2351, false, 40), (2353, true, 18), (2354, true, 8), (2356, true, 18)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
