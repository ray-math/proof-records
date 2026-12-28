import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 70). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 28), (21, true, 6), (36, true, 22), (46, true, 22), (97, true, 6), (129, true, 6), (153, true, 22), (182, true, 6), (195, true, 22), (203, true, 22), (206, true, 6), (209, true, 22), (213, true, 22), (215, true, 16), (217, true, 6), (229, true, 4), (231, true, 2), (239, true, 22), (244, true, 6), (250, true, 6), (258, true, 6), (267, true, 6), (288, true, 6), (296, true, 22), (303, true, 6), (307, true, 6), (317, true, 6), (326, true, 2), (328, true, 4), (343, true, 22), (348, true, 6), (357, true, 2), (359, true, 20), (365, true, 44), (373, true, 6), (384, true, 28), (395, true, 6), (414, true, 6), (423, true, 20), (425, true, 2), (478, true, 11), (662, true, 28), (663, true, 28), (664, true, 28), (665, true, 6), (666, true, 28), (667, true, 22), (670, true, 6), (2379, true, 22), (2381, false, 106), (2382, false, 52), (2383, true, 6), (2385, true, 22), (2386, true, 22)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 24), (30, true, 140), (31, true, 56), (36, true, 154), (47, true, 98), (66, true, 28), (69, true, 28), (96, true, 24), (127, true, 24), (149, true, 154), (164, true, 14), (178, true, 24), (188, true, 14), (195, true, 168), (203, true, 168), (206, true, 14), (208, true, 20), (209, true, 170), (210, true, 16), (211, true, 16), (213, true, 168), (215, true, 182), (220, true, 10), (229, true, 14), (239, true, 154), (246, true, 14), (250, true, 28), (260, true, 14), (264, true, 10), (266, true, 24), (275, true, 24), (286, true, 14), (296, true, 154), (301, true, 14), (307, true, 28), (313, true, 14), (321, true, 10), (323, true, 24), (332, true, 24), (343, true, 154), (349, true, 28), (357, true, 96), (359, true, 58), (365, true, 308), (374, true, 28), (383, true, 182), (393, true, 42), (406, true, 24), (409, true, 52), (428, true, 34), (429, true, 144), (457, true, 14), (478, true, 63), (662, true, 178), (663, true, 178), (664, true, 178), (665, true, 178), (666, true, 178), (667, true, 154), (669, true, 10), (670, true, 14), (2379, true, 154), (2381, false, 868), (2382, true, 154), (2383, false, 424)]
    [(102, false, 14), (108, false, 14), (116, false, 14)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
