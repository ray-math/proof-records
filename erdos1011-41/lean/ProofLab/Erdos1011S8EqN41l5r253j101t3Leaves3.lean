import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 3). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 14), (5, true, 4), (14, true, 2), (21, true, 2), (36, true, 8), (46, true, 8), (47, true, 4), (66, true, 6), (69, true, 6), (88, true, 2), (92, true, 8), (122, true, 8), (128, true, 2), (142, true, 2), (153, true, 6), (156, true, 2), (163, true, 2), (170, true, 10), (180, true, 2), (195, true, 6), (200, true, 2), (205, true, 4), (206, true, 4), (211, true, 6), (216, true, 6), (226, true, 2), (239, true, 2), (244, true, 8), (251, true, 10), (258, true, 8), (291, true, 2), (296, true, 2), (301, true, 2), (303, true, 6), (307, true, 8), (313, true, 8), (319, true, 2), (324, true, 2), (332, true, 2), (338, true, 2), (343, true, 2), (349, true, 2), (359, true, 2), (365, true, 8), (373, true, 10), (384, true, 10), (395, true, 10), (406, true, 2), (411, true, 2), (423, true, 2), (478, true, 3), (662, true, 14), (663, true, 16), (664, true, 16), (665, true, 8), (666, true, 14), (667, true, 6), (696, true, 8), (795, true, 2), (2349, false, 30), (2350, true, 8), (2352, false, 82), (2353, true, 6), (2354, true, 14), (2355, false, 22)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 14), (14, true, 2), (21, true, 8), (36, true, 16), (39, true, 4), (46, true, 16), (47, true, 10), (66, true, 10), (69, true, 10), (88, true, 6), (117, true, 4), (129, true, 2), (153, true, 10), (156, true, 2), (163, true, 6), (170, true, 2), (182, true, 2), (195, true, 10), (200, true, 6), (205, true, 4), (211, true, 10), (215, true, 2), (216, true, 8), (226, true, 6), (239, true, 6), (244, true, 4), (251, true, 10), (258, true, 2), (283, true, 4), (291, true, 2), (296, true, 6), (303, true, 4), (307, true, 8), (317, true, 2), (321, true, 2), (328, true, 2), (332, true, 2), (338, true, 2), (343, true, 6), (352, true, 2), (359, true, 2), (365, true, 16), (373, true, 6), (384, true, 10), (395, true, 4), (406, true, 2), (417, true, 2), (423, true, 2), (478, true, 5), (662, true, 14), (663, true, 16), (664, true, 20), (665, true, 8), (666, true, 18), (667, true, 10), (801, true, 4), (803, true, 2), (812, true, 2), (814, true, 2), (815, true, 2), (820, true, 2), (823, true, 2), (824, true, 2), (825, true, 2), (826, true, 4), (827, true, 2), (831, true, 2), (857, true, 2), (956, true, 2), (2349, false, 50), (2352, false, 58), (2353, true, 10), (2354, true, 14), (2355, true, 10)]
    [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1190, false, 2), (1254, false, 2), (1262, false, 2), (1270, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
