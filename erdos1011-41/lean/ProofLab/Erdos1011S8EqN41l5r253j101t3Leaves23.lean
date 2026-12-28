import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 23). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 59), (21, true, 14), (36, true, 36), (39, true, 14), (66, true, 36), (69, true, 36), (98, true, 14), (102, true, 9), (128, true, 10), (129, true, 4), (133, true, 9), (153, true, 36), (182, true, 14), (189, true, 9), (195, true, 36), (205, true, 9), (211, true, 36), (215, true, 9), (216, true, 23), (217, true, 4), (220, true, 14), (227, true, 9), (234, true, 9), (241, true, 9), (248, true, 9), (262, true, 13), (264, true, 1), (271, true, 14), (275, true, 23), (284, true, 9), (291, true, 9), (298, true, 9), (305, true, 9), (321, true, 14), (324, true, 14), (332, true, 23), (346, true, 9), (357, true, 9), (368, true, 45), (380, true, 9), (406, true, 12), (407, true, 2), (411, true, 12), (418, true, 2), (423, true, 23), (478, true, 18), (662, true, 50), (663, true, 50), (664, true, 50), (665, true, 14), (666, true, 59), (667, true, 36), (669, true, 14), (720, true, 9), (2349, true, 36), (2351, false, 151), (2352, true, 45), (2353, true, 45), (2354, true, 41), (2355, true, 36)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 1582), (1, true, 262), (6, true, 400), (34, true, 100), (35, true, 58), (36, true, 1946), (46, true, 1782), (47, true, 1782), (66, true, 1810), (69, true, 1810), (86, true, 14), (91, true, 74), (97, true, 276), (117, true, 14), (122, true, 74), (128, true, 276), (151, true, 1782), (160, true, 42), (168, true, 102), (179, true, 304), (188, true, 14), (189, true, 14), (195, true, 1810), (203, true, 56), (205, true, 238), (211, true, 1838), (213, true, 56), (217, true, 1852), (221, true, 112), (229, true, 178), (242, true, 28), (246, true, 252), (248, true, 252), (256, true, 252), (264, true, 112), (267, true, 290), (278, true, 112), (286, true, 178), (299, true, 28), (303, true, 252), (305, true, 252), (313, true, 252), (321, true, 112), (324, true, 290), (335, true, 112), (345, true, 28), (348, true, 206), (359, true, 28), (370, true, 702), (371, true, 1108), (377, true, 252), (380, true, 308), (393, true, 308), (407, true, 112), (411, true, 346), (428, true, 168), (457, true, 28), (478, true, 863), (662, true, 2132), (663, true, 350), (664, true, 1968), (665, true, 1968), (666, true, 2146), (667, true, 1782), (669, true, 112), (692, true, 14), (696, true, 74), (778, true, 164), (2349, true, 1796), (2350, true, 46), (2351, true, 1960)]
    [(108, false, 28), (116, false, 28), (228, false, 28)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
