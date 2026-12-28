import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 9). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 4), (5, true, 4), (21, true, 2), (36, true, 4), (47, true, 4), (51, true, 2), (66, true, 2), (69, true, 2), (86, true, 2), (91, true, 2), (119, true, 2), (122, true, 2), (153, true, 2), (164, true, 2), (168, true, 2), (195, true, 2), (200, true, 2), (206, true, 2), (211, true, 2), (215, true, 2), (226, true, 2), (239, true, 2), (246, true, 2), (250, true, 4), (256, true, 2), (283, true, 2), (296, true, 2), (301, true, 2), (307, true, 4), (315, true, 2), (343, true, 2), (365, true, 4), (374, true, 2), (383, true, 4), (396, true, 2), (478, true, 1), (662, true, 4), (663, true, 4), (664, true, 6), (665, true, 4), (666, true, 6), (667, true, 2), (696, true, 2), (801, true, 2), (2349, false, 32), (2350, true, 2), (2351, false, 16), (2352, false, 4), (2353, true, 4), (2354, true, 2), (2355, true, 4)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 40), (36, true, 60), (47, true, 60), (56, true, 22), (66, true, 78), (69, true, 78), (86, true, 30), (96, true, 10), (119, true, 30), (127, true, 10), (153, true, 52), (164, true, 56), (171, true, 26), (178, true, 36), (188, true, 26), (195, true, 78), (200, true, 30), (203, true, 52), (206, true, 10), (208, true, 55), (209, true, 47), (210, true, 49), (211, true, 63), (213, true, 52), (214, true, 12), (215, true, 116), (226, true, 30), (231, true, 10), (239, true, 56), (246, true, 10), (250, true, 40), (260, true, 10), (266, true, 10), (283, true, 30), (286, true, 10), (296, true, 56), (301, true, 10), (308, true, 40), (315, true, 10), (323, true, 10), (343, true, 56), (349, true, 20), (353, true, 16), (357, true, 26), (365, true, 108), (374, true, 10), (383, true, 92), (396, true, 62), (409, true, 62), (423, true, 4), (424, true, 34), (429, true, 14), (457, true, 26), (662, true, 40), (663, true, 40), (664, true, 70), (665, true, 18), (666, true, 70), (667, true, 30), (670, true, 10), (801, true, 30), (2349, false, 478), (2350, true, 30), (2351, false, 274), (2352, true, 30), (2353, false, 290)]
    [(108, false, 26), (116, false, 26), (228, false, 26)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
