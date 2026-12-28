import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 12). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 70), (11, true, 16), (14, true, 18), (21, true, 12), (36, true, 64), (47, true, 64), (66, true, 58), (69, true, 58), (102, true, 6), (117, true, 6), (152, true, 58), (157, true, 6), (160, true, 6), (171, true, 6), (174, true, 6), (181, true, 6), (188, true, 6), (195, true, 58), (200, true, 6), (211, true, 58), (215, true, 6), (216, true, 12), (217, true, 40), (220, true, 12), (234, true, 6), (239, true, 6), (262, true, 12), (269, true, 6), (275, true, 14), (276, true, 4), (283, true, 6), (296, true, 6), (305, true, 6), (321, true, 12), (328, true, 6), (332, true, 2), (335, true, 10), (339, true, 6), (343, true, 6), (353, true, 6), (357, true, 6), (365, true, 64), (374, true, 6), (380, true, 6), (396, true, 6), (407, true, 18), (413, true, 12), (423, true, 18), (478, true, 29), (662, true, 70), (663, true, 70), (664, true, 6), (665, true, 76), (666, true, 64), (667, true, 42), (803, true, 6), (814, true, 6), (815, true, 6), (821, true, 6), (824, true, 6), (825, true, 6), (826, true, 6), (827, true, 12), (839, true, 6), (858, true, 6), (944, true, 6), (2349, false, 54), (2350, true, 64), (2351, false, 30), (2352, true, 64), (2354, true, 18), (2355, true, 64), (2357, true, 58)]
    [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1190, false, 6), (1254, false, 6), (1262, false, 6), (1270, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 18), (21, true, 4), (36, true, 14), (39, true, 4), (47, true, 14), (66, true, 14), (69, true, 14), (98, true, 4), (128, true, 4), (152, true, 14), (180, true, 4), (195, true, 14), (211, true, 14), (216, true, 4), (217, true, 10), (220, true, 4), (262, true, 4), (269, true, 4), (275, true, 4), (321, true, 4), (324, true, 4), (335, true, 4), (365, true, 14), (407, true, 4), (411, true, 2), (418, true, 2), (423, true, 2), (424, true, 2), (478, true, 7), (662, true, 18), (663, true, 18), (664, true, 4), (665, true, 18), (666, true, 18), (667, true, 14), (669, true, 4), (2350, true, 14), (2352, true, 14), (2354, true, 4), (2355, true, 14), (2356, true, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
