import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 12). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 97), (21, true, 9), (36, true, 81), (66, true, 72), (69, true, 72), (98, true, 9), (102, true, 25), (128, true, 9), (133, true, 25), (152, true, 72), (180, true, 9), (188, true, 24), (189, true, 1), (195, true, 72), (205, true, 34), (211, true, 72), (216, true, 25), (217, true, 47), (226, true, 25), (231, true, 9), (235, true, 25), (239, true, 25), (246, true, 9), (248, true, 34), (260, true, 9), (269, true, 9), (276, true, 5), (278, true, 20), (283, true, 25), (286, true, 9), (292, true, 25), (296, true, 25), (303, true, 9), (305, true, 4), (307, true, 30), (313, true, 9), (324, true, 9), (333, true, 21), (335, true, 4), (343, true, 25), (349, true, 9), (360, true, 25), (365, true, 97), (378, true, 9), (383, true, 34), (393, true, 9), (411, true, 9), (425, true, 25), (478, true, 36), (662, true, 81), (663, true, 81), (665, true, 72), (666, true, 106), (667, true, 72), (720, true, 25), (778, true, 9), (2349, false, 214), (2350, true, 25), (2352, true, 97), (2353, true, 59), (2354, true, 81), (2355, true, 97), (2356, true, 72)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(5, true, 1), (36, true, 1), (46, true, 1), (47, true, 1), (92, true, 1), (123, true, 1), (171, true, 1), (200, true, 1), (226, true, 1), (239, true, 1), (244, true, 1), (251, true, 1), (258, true, 1), (283, true, 1), (296, true, 1), (301, true, 1), (308, true, 1), (315, true, 1), (343, true, 1), (365, true, 1), (374, true, 1), (383, true, 1), (395, true, 1), (664, true, 1), (665, true, 1), (666, true, 1), (774, true, 1), (2349, false, 9), (2351, true, 1), (2352, false, 6), (2353, false, 7)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
