import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 37). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 19), (21, true, 17), (36, true, 10), (39, true, 4), (66, true, 6), (69, true, 6), (86, true, 4), (96, true, 13), (127, true, 17), (142, true, 4), (151, true, 6), (157, true, 4), (160, true, 7), (169, true, 2), (171, true, 2), (178, true, 17), (189, true, 3), (195, true, 6), (203, true, 6), (211, true, 9), (213, true, 6), (215, true, 13), (220, true, 13), (231, true, 4), (242, true, 3), (246, true, 4), (248, true, 4), (260, true, 4), (264, true, 13), (271, true, 17), (278, true, 13), (298, true, 3), (319, true, 3), (321, true, 10), (323, true, 17), (332, true, 13), (345, true, 3), (352, true, 4), (357, true, 3), (370, true, 9), (377, true, 4), (388, true, 10), (399, true, 7), (406, true, 13), (417, true, 20), (428, true, 19), (457, true, 3), (662, true, 19), (663, true, 17), (664, true, 23), (665, true, 19), (666, true, 19), (667, true, 6), (669, true, 13), (794, true, 4), (2151, false, 9), (2152, true, 10), (2153, true, 13), (2154, false, 30), (2155, false, 77), (2156, true, 6), (2157, true, 6), (2158, true, 10), (2159, false, 141)]
    [(102, false, 3), (108, false, 3), (116, false, 3), (228, false, 3)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 8), (21, true, 9), (31, true, 2), (36, true, 29), (47, true, 5), (66, true, 8), (69, true, 8), (96, true, 21), (117, true, 3), (127, true, 18), (142, true, 3), (151, true, 8), (157, true, 3), (160, true, 7), (169, true, 3), (178, true, 21), (189, true, 4), (195, true, 8), (203, true, 8), (209, true, 12), (213, true, 8), (215, true, 33), (241, true, 4), (266, true, 21), (288, true, 3), (298, true, 4), (303, true, 3), (305, true, 3), (317, true, 3), (323, true, 21), (346, true, 4), (353, true, 3), (357, true, 4), (368, true, 12), (378, true, 3), (380, true, 11), (400, true, 7), (409, true, 25), (423, true, 8), (457, true, 4), (662, true, 29), (663, true, 18), (664, true, 8), (665, true, 11), (666, true, 26), (667, true, 8), (776, true, 18), (782, true, 3), (2151, false, 16), (2152, true, 29), (2154, false, 24), (2155, false, 162), (2156, true, 8), (2157, true, 8), (2158, true, 8), (2159, true, 29)]
    [(102, false, 4), (108, false, 4), (116, false, 4), (228, false, 4)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
