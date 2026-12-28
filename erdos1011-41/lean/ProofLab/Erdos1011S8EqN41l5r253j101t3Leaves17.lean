import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 17). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 141), (5, true, 56), (36, true, 116), (53, true, 48), (66, true, 108), (69, true, 108), (91, true, 33), (98, true, 8), (102, true, 15), (122, true, 33), (129, true, 8), (133, true, 15), (151, true, 108), (168, true, 33), (180, true, 2), (181, true, 6), (189, true, 15), (195, true, 108), (200, true, 23), (206, true, 33), (211, true, 108), (217, true, 108), (235, true, 23), (239, true, 23), (246, true, 33), (250, true, 33), (256, true, 33), (262, true, 8), (267, true, 8), (276, true, 23), (292, true, 23), (296, true, 23), (303, true, 33), (307, true, 33), (313, true, 33), (319, true, 8), (326, true, 8), (333, true, 23), (359, true, 4), (360, true, 19), (365, true, 131), (378, true, 33), (383, true, 33), (392, true, 1), (393, true, 32), (403, true, 8), (411, true, 8), (425, true, 23), (478, true, 54), (662, true, 164), (663, true, 56), (664, true, 141), (665, true, 141), (666, true, 164), (667, true, 108), (696, true, 33), (723, true, 15), (750, true, 8), (2349, false, 280), (2350, true, 48), (2351, true, 131), (2352, true, 131), (2353, true, 131), (2354, true, 108)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(6, true, 50), (30, true, 24), (31, true, 16), (36, true, 106), (46, true, 82), (47, true, 90), (56, true, 196), (66, true, 294), (69, true, 294), (86, true, 8), (97, true, 14), (117, true, 8), (128, true, 14), (149, true, 62), (150, true, 112), (151, true, 112), (152, true, 8), (160, true, 8), (180, true, 14), (195, true, 294), (208, true, 269), (209, true, 95), (210, true, 87), (211, true, 381), (215, true, 302), (221, true, 14), (229, true, 8), (244, true, 8), (248, true, 8), (256, true, 8), (263, true, 14), (267, true, 22), (277, true, 14), (286, true, 8), (301, true, 8), (305, true, 8), (313, true, 8), (320, true, 14), (324, true, 22), (334, true, 14), (349, true, 8), (368, true, 98), (370, true, 98), (371, true, 98), (373, true, 8), (380, true, 8), (393, true, 8), (404, true, 14), (410, true, 22), (426, true, 14), (478, true, 147), (664, true, 112), (665, true, 120), (666, true, 120), (667, true, 98), (669, true, 14), (800, true, 8), (2349, true, 106), (2350, false, 538)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
