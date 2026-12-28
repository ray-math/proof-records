import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 28). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 2), (25, true, 2), (34, true, 2), (35, true, 2), (36, true, 6), (46, true, 2), (47, true, 2), (66, true, 4), (69, true, 4), (96, true, 2), (127, true, 2), (178, true, 2), (195, true, 4), (203, true, 4), (208, true, 2), (210, true, 8), (213, true, 4), (215, true, 8), (218, true, 2), (220, true, 2), (268, true, 2), (323, true, 2), (370, true, 2), (380, true, 2), (394, true, 2), (412, true, 4), (429, true, 2), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 2), (665, true, 2), (666, true, 4), (667, true, 2), (776, true, 2), (2152, true, 4), (2153, false, 22), (2154, false, 18)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (228, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 9), (25, true, 11), (34, true, 2), (35, true, 4), (36, true, 8), (46, true, 6), (47, true, 6), (48, true, 2), (66, true, 11), (69, true, 12), (86, true, 3), (97, true, 2), (117, true, 3), (128, true, 2), (160, true, 3), (179, true, 2), (195, true, 12), (203, true, 12), (207, true, 2), (211, true, 18), (213, true, 12), (214, true, 6), (216, true, 27), (230, true, 5), (245, true, 5), (252, true, 5), (259, true, 5), (268, true, 5), (287, true, 5), (302, true, 5), (309, true, 5), (314, true, 5), (325, true, 5), (350, true, 5), (370, true, 4), (371, true, 2), (375, true, 5), (386, true, 11), (394, true, 11), (412, true, 11), (424, true, 3), (425, true, 3), (438, true, 3), (662, true, 8), (663, true, 8), (664, true, 6), (665, true, 6), (666, true, 11), (667, true, 6), (692, true, 3), (778, true, 2), (2151, false, 3), (2152, true, 9), (2153, false, 96), (2155, false, 69)]
    [(102, false, 6), (108, false, 6), (110, false, 1), (116, false, 6), (228, false, 6)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
