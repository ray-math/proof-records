import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 34). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 18), (21, true, 26), (30, true, 2), (36, true, 14), (39, true, 6), (66, true, 4), (69, true, 4), (97, true, 28), (129, true, 28), (151, true, 2), (160, true, 2), (168, true, 2), (179, true, 30), (189, true, 2), (195, true, 4), (203, true, 4), (205, true, 2), (211, true, 6), (213, true, 4), (215, true, 18), (220, true, 14), (229, true, 2), (241, true, 2), (244, true, 2), (248, true, 4), (256, true, 4), (264, true, 14), (267, true, 30), (275, true, 16), (288, true, 2), (298, true, 2), (303, true, 2), (305, true, 4), (317, true, 4), (319, true, 14), (326, true, 30), (332, true, 16), (346, true, 2), (348, true, 4), (357, true, 2), (368, true, 4), (378, true, 4), (380, true, 6), (392, true, 6), (403, true, 16), (410, true, 32), (423, true, 18), (436, true, 1), (662, true, 30), (663, true, 28), (664, true, 18), (665, true, 18), (666, true, 30), (667, true, 2), (669, true, 14), (670, true, 2), (776, true, 12), (2151, false, 16), (2152, true, 14), (2153, true, 12), (2154, false, 78), (2155, false, 22), (2156, false, 138), (2157, true, 2), (2158, true, 2), (2159, false, 88)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (228, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (21, true, 6), (30, true, 3), (36, true, 4), (39, true, 1), (66, true, 2), (69, true, 2), (86, true, 2), (96, true, 4), (127, true, 6), (141, true, 2), (150, true, 2), (156, true, 2), (160, true, 3), (168, true, 2), (179, true, 6), (188, true, 1), (195, true, 2), (203, true, 2), (211, true, 3), (213, true, 2), (215, true, 5), (220, true, 4), (231, true, 2), (241, true, 1), (246, true, 2), (248, true, 2), (256, true, 2), (264, true, 4), (267, true, 6), (275, true, 4), (298, true, 1), (321, true, 4), (323, true, 6), (332, true, 4), (345, true, 1), (348, true, 2), (357, true, 1), (368, true, 3), (377, true, 2), (380, true, 4), (392, true, 3), (406, true, 4), (410, true, 7), (428, true, 6), (457, true, 1), (662, true, 4), (663, true, 8), (664, true, 8), (665, true, 6), (666, true, 6), (667, true, 2), (669, true, 4), (794, true, 2), (2151, false, 9), (2152, true, 4), (2153, true, 4), (2154, false, 17), (2155, false, 24), (2156, false, 31), (2157, true, 2), (2158, true, 2), (2159, true, 2), (2160, false, 19)]
    [(102, false, 1), (108, false, 1), (116, false, 1), (228, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
