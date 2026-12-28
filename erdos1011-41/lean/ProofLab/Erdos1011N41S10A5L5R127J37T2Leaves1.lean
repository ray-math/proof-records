import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse1)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 22), (10, true, 22), (11, true, 22), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 11), (17, true, 44), (18, true, 2), (19, true, 2), (21, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 22), (29, true, 22), (30, true, 22), (33, true, 22), (34, true, 328), (38, true, 2), (40, true, 2), (43, true, 2), (44, true, 2), (45, true, 68), (51, true, 2), (54, true, 2), (55, true, 2), (56, true, 68), (59, true, 2), (60, true, 22), (61, true, 22), (63, true, 22), (65, true, 2), (69, true, 68), (70, true, 22), (71, true, 22), (74, true, 22), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 2), (79, true, 10), (80, true, 22), (81, true, 14), (82, true, 22), (83, true, 68), (85, true, 22), (86, true, 22), (88, true, 22), (90, true, 2), (91, true, 31), (92, true, 22), (94, true, 22), (95, true, 22), (96, false, 328)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse1)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 8), (3, true, 4), (7, true, 4), (9, true, 4), (12, true, 4), (13, true, 4), (16, true, 4), (17, true, 8), (20, true, 5), (22, true, 5), (23, true, 4), (24, true, 1), (28, true, 4), (30, true, 4), (31, true, 4), (32, true, 5), (33, true, 4), (35, true, 4), (36, true, 20), (37, true, 44), (39, true, 5), (41, true, 5), (42, true, 5), (46, true, 12), (47, true, 2), (48, true, 3), (49, true, 3), (50, true, 2), (52, true, 5), (53, true, 5), (57, true, 12), (58, true, 5), (60, true, 8), (62, true, 1), (64, true, 8), (66, true, 4), (67, true, 4), (68, true, 4), (70, true, 3), (71, true, 8), (72, true, 3), (73, true, 3), (76, true, 3), (77, true, 14), (82, true, 12), (84, true, 12), (85, true, 1), (86, true, 8), (87, true, 8), (89, true, 5), (91, true, 1), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, false, 20), (98, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
