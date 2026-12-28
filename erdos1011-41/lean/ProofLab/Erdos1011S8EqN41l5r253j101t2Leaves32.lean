import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 32). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 26), (1, true, 6), (21, true, 6), (25, true, 6), (36, true, 6), (47, true, 6), (48, true, 26), (53, true, 6), (66, true, 6), (69, true, 6), (97, true, 4), (128, true, 4), (154, true, 6), (179, true, 2), (180, true, 2), (195, true, 6), (210, true, 6), (217, true, 6), (221, true, 20), (263, true, 20), (270, true, 12), (277, true, 20), (320, true, 20), (327, true, 12), (334, true, 20), (371, true, 6), (404, true, 20), (415, true, 12), (426, true, 20), (478, true, 3), (662, true, 26), (663, true, 26), (664, true, 26), (665, true, 26), (666, true, 20), (667, true, 6), (669, true, 4), (803, true, 8), (821, true, 8), (824, true, 8), (827, true, 8), (830, true, 8), (858, true, 8), (2349, true, 6), (2350, true, 6), (2351, true, 8), (2352, false, 208)]
    [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1270, false, 8)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(6, true, 4), (21, true, 1), (34, true, 4), (35, true, 2), (36, true, 5), (39, true, 4), (47, true, 4), (66, true, 4), (69, true, 4), (98, true, 1), (128, true, 1), (152, true, 4), (181, true, 1), (195, true, 4), (210, true, 4), (216, true, 5), (269, true, 1), (324, true, 1), (370, true, 1), (371, true, 3), (413, true, 1), (478, true, 2), (662, true, 5), (663, true, 5), (665, true, 4), (666, true, 5), (667, true, 4), (776, true, 1), (2349, true, 5), (2350, true, 4), (2352, true, 4), (2356, false, 15)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
