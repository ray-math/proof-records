import ProofLab.Erdos1011N41S8L5R63J37T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse23)
    (cert := [(0, true, 52), (1, true, 2), (2, true, 8), (3, true, 27), (4, true, 2), (5, true, 30), (6, true, 14), (7, true, 30), (8, true, 16), (9, true, 14), (10, true, 3), (11, true, 14), (12, true, 3), (14, true, 3), (15, true, 14), (16, true, 36), (17, true, 52), (18, true, 36), (21, true, 14), (22, true, 206), (23, true, 3), (24, true, 16), (25, true, 14), (26, true, 30), (28, true, 3), (29, true, 16), (30, true, 14), (31, true, 30), (32, true, 14), (33, true, 30), (35, true, 19), (36, true, 30), (37, true, 19), (42, true, 6), (43, true, 6), (44, true, 13), (45, true, 2), (47, true, 4), (48, true, 30), (49, true, 16), (50, true, 46), (51, true, 17), (52, true, 3), (53, true, 3), (55, true, 5), (56, true, 50), (57, true, 66), (58, true, 16), (60, true, 14), (61, true, 30), (63, false, 206), (65, true, 88), (66, true, 16), (67, true, 16), (68, false, 66), (69, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse23)
    (cert := [(0, true, 5), (1, true, 3), (3, true, 5), (5, true, 5), (6, true, 1), (7, true, 4), (8, true, 4), (9, true, 1), (10, true, 2), (12, true, 2), (13, true, 1), (14, true, 2), (16, true, 2), (17, true, 5), (19, true, 4), (20, true, 1), (22, true, 16), (23, true, 2), (24, true, 4), (26, true, 2), (27, true, 1), (28, true, 2), (29, true, 5), (31, true, 2), (32, true, 1), (33, true, 6), (34, true, 3), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 4), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 1), (48, true, 2), (49, true, 2), (50, true, 6), (51, true, 1), (54, true, 2), (56, true, 1), (57, true, 4), (58, true, 4), (59, true, 1), (61, true, 6), (63, false, 16), (65, true, 7), (66, true, 5), (67, true, 4), (68, true, 2), (69, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
