import ProofLab.Erdos1011N41S10A5L5R127J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t3_sparse1)
    (cert := [(0, true, 2), (1, true, 14), (2, true, 14), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 14), (10, true, 16), (11, true, 14), (12, true, 12), (14, true, 4), (15, true, 4), (16, true, 12), (17, true, 12), (18, true, 4), (19, true, 32), (21, true, 1), (23, true, 1), (24, true, 1), (25, true, 16), (26, true, 16), (27, true, 16), (29, true, 1), (30, true, 16), (31, true, 16), (32, true, 208), (35, true, 1), (37, true, 1), (39, true, 1), (41, true, 48), (42, true, 1), (45, true, 1), (47, true, 1), (49, true, 1), (53, true, 48), (55, true, 1), (56, true, 15), (57, true, 14), (58, true, 12), (59, true, 8), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 15), (66, true, 2), (67, true, 16), (69, true, 15), (70, true, 16), (71, true, 14), (72, true, 4), (74, true, 48), (78, true, 48), (79, true, 15), (80, true, 15), (81, true, 12), (84, true, 7), (85, true, 1), (86, true, 23), (87, true, 16), (88, true, 16), (89, true, 16), (90, true, 16), (91, true, 16), (92, false, 208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t3_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 8), (6, true, 4), (9, true, 4), (13, true, 4), (14, true, 8), (15, true, 8), (19, true, 12), (20, true, 5), (21, true, 2), (22, true, 7), (24, true, 7), (25, true, 20), (28, true, 7), (30, true, 80), (31, true, 8), (33, true, 8), (34, true, 72), (36, true, 7), (38, true, 7), (39, true, 7), (40, true, 20), (43, true, 1), (44, true, 6), (45, true, 6), (46, true, 1), (47, true, 7), (48, true, 6), (49, true, 1), (50, true, 8), (51, true, 8), (52, true, 4), (54, true, 7), (56, true, 3), (58, true, 16), (59, true, 8), (60, true, 20), (64, true, 1), (65, true, 8), (66, true, 1), (68, true, 17), (69, true, 1), (70, true, 2), (72, true, 24), (73, true, 20), (75, true, 8), (76, true, 8), (77, true, 4), (79, true, 1), (80, true, 8), (82, true, 8), (83, true, 10), (85, true, 7), (86, true, 3), (87, true, 8), (89, true, 8), (90, true, 80), (91, true, 8), (92, true, 8), (93, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
