import ProofLab.Erdos1011N41S8L5R63J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 4), (8, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 69), (32, true, 9), (34, true, 6), (35, true, 9), (36, true, 6), (38, true, 9), (39, true, 1), (41, true, 5), (44, true, 6), (46, true, 6), (48, true, 12), (49, true, 2), (51, true, 1), (53, true, 3), (55, true, 3), (57, true, 1), (58, true, 2), (59, true, 2), (60, false, 69)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (230, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse0)
    (cert := [(5, true, 2), (6, true, 6), (7, true, 4), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 4), (17, true, 2), (18, true, 2), (19, true, 34), (21, true, 46), (22, true, 4), (24, true, 12), (26, true, 4), (27, true, 4), (29, true, 10), (33, true, 10), (37, true, 8), (40, true, 4), (42, true, 4), (43, true, 10), (45, true, 10), (47, true, 16), (50, true, 6), (52, true, 6), (54, true, 2), (56, true, 1), (61, false, 4), (62, false, 34), (64, false, 8), (65, false, 14), (66, false, 10), (67, false, 2), (68, false, 4), (70, false, 2), (72, false, 46)])
    (bcert := [(166, false, 2), (230, false, 2), (236, false, 2), (294, false, 8), (300, false, 8), (302, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
