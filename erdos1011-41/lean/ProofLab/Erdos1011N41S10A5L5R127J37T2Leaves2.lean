import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse2)
    (cert := [(0, true, 3), (1, true, 11), (4, true, 19), (5, true, 3), (6, true, 8), (7, true, 25), (9, true, 8), (12, true, 22), (13, true, 14), (15, true, 22), (16, true, 22), (18, true, 22), (20, true, 14), (21, true, 19), (22, true, 25), (25, true, 22), (26, true, 3), (28, true, 11), (29, true, 11), (30, true, 8), (31, true, 3), (32, true, 22), (34, true, 11), (35, true, 22), (37, true, 22), (38, true, 102), (40, true, 22), (41, true, 8), (42, true, 3), (43, true, 11), (45, true, 11), (47, true, 22), (48, true, 11), (50, true, 11), (53, true, 11), (55, true, 11), (56, true, 22), (58, true, 8), (59, true, 3), (60, true, 17), (61, true, 3), (63, true, 13), (64, true, 22), (66, true, 6), (68, true, 12), (69, true, 14), (70, true, 1), (73, true, 33), (77, true, 22), (78, true, 22), (79, true, 3), (80, true, 17), (81, true, 13), (86, true, 11), (88, true, 14), (89, true, 14), (90, true, 22), (91, true, 22), (92, true, 22), (93, false, 102), (94, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse2)
    (cert := [(1, true, 168), (2, true, 38), (3, true, 38), (4, true, 168), (7, true, 168), (8, true, 120), (10, true, 76), (11, true, 76), (14, true, 168), (15, true, 48), (16, true, 48), (17, true, 120), (18, true, 144), (19, true, 96), (23, true, 24), (24, true, 24), (27, true, 54), (28, true, 54), (29, true, 108), (30, true, 84), (31, true, 24), (32, true, 92), (33, true, 38), (34, true, 108), (35, true, 168), (36, true, 588), (37, true, 168), (39, true, 168), (42, true, 108), (43, true, 108), (44, true, 84), (46, true, 24), (47, true, 130), (48, true, 48), (49, true, 60), (51, true, 108), (52, true, 108), (54, true, 108), (56, true, 92), (57, true, 38), (59, true, 108), (62, true, 276), (64, true, 130), (65, true, 60), (66, true, 168), (67, true, 12), (69, true, 36), (71, true, 48), (72, true, 36), (74, true, 72), (75, true, 168), (76, true, 48), (77, true, 130), (78, true, 130), (79, true, 12), (80, true, 168), (81, true, 96), (82, true, 48), (83, true, 48), (84, true, 48), (85, true, 24), (86, true, 41), (87, true, 19), (88, true, 168), (89, true, 48), (90, true, 168), (91, true, 168), (92, true, 168), (93, true, 168), (94, false, 588)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
