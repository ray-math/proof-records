import ProofLab.Erdos1011N41S8L5R63J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 4), (10, true, 2), (12, true, 2), (14, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (27, true, 2), (30, true, 2), (32, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (43, true, 69), (47, true, 9), (50, true, 6), (53, true, 9), (55, true, 6), (58, true, 9), (59, true, 1), (60, true, 5), (64, true, 6), (67, true, 6), (69, true, 12), (71, true, 2), (73, true, 1), (77, true, 3), (78, true, 3), (81, true, 1), (82, true, 2), (83, true, 2), (85, false, 69)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (230, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 2), (4, true, 3), (5, true, 7), (6, true, 6), (7, true, 11), (8, true, 18), (9, true, 1), (11, true, 18), (13, true, 1), (15, true, 9), (16, true, 9), (17, true, 1), (18, true, 9), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 138), (28, true, 159), (29, true, 18), (31, true, 1), (33, true, 18), (34, true, 1), (35, true, 18), (36, true, 38), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (44, true, 6), (45, true, 9), (46, true, 9), (47, true, 2), (48, true, 18), (49, true, 38), (51, true, 9), (52, true, 9), (53, true, 2), (54, true, 1), (56, true, 10), (57, true, 10), (61, true, 9), (62, true, 9), (63, true, 38), (65, true, 1), (66, true, 38), (68, true, 58), (70, true, 1), (71, true, 5), (72, true, 14), (74, true, 1), (75, true, 1), (76, true, 18), (79, true, 9), (80, true, 1), (81, true, 10), (82, true, 1), (83, true, 9), (84, true, 1), (85, true, 6), (86, false, 18), (87, false, 138), (88, false, 27), (89, false, 38), (90, false, 159)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
