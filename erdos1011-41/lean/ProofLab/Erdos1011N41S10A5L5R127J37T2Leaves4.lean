import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse4)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 5), (4, true, 9), (5, true, 14), (6, true, 9), (7, true, 5), (8, true, 5), (9, true, 9), (10, true, 9), (11, true, 5), (12, true, 5), (13, true, 4), (14, true, 6), (15, true, 10), (16, true, 8), (17, true, 2), (18, true, 6), (19, true, 4), (20, true, 20), (22, true, 10), (24, true, 68), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 36), (32, true, 54), (33, true, 10), (35, true, 10), (37, true, 10), (38, true, 20), (40, true, 10), (42, true, 10), (43, true, 6), (44, true, 4), (45, true, 10), (46, true, 8), (47, true, 12), (49, true, 10), (50, true, 4), (51, true, 14), (52, true, 12), (53, true, 6), (54, true, 14), (55, true, 14), (58, true, 16), (60, true, 8), (62, true, 22), (64, true, 19), (65, true, 1), (66, true, 2), (67, true, 9), (68, true, 9), (71, true, 30), (73, true, 10), (75, true, 9), (76, true, 14), (77, true, 68), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 14), (82, true, 14), (83, false, 54), (84, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse4)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (5, true, 16), (7, true, 16), (8, true, 16), (11, true, 16), (15, true, 7), (16, true, 7), (19, true, 7), (21, true, 16), (23, true, 7), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 16), (31, true, 16), (33, true, 7), (34, true, 7), (36, true, 3), (37, true, 4), (38, true, 16), (39, true, 7), (41, true, 2), (42, true, 5), (43, true, 7), (45, true, 7), (47, true, 16), (48, true, 7), (50, true, 9), (51, true, 14), (53, true, 16), (55, true, 9), (56, true, 2), (57, true, 9), (59, true, 3), (60, true, 13), (61, true, 2), (63, true, 8), (65, true, 16), (67, true, 16), (69, true, 9), (70, true, 9), (72, true, 5), (73, true, 7), (74, true, 1), (76, true, 16), (77, true, 16), (78, true, 16), (79, true, 16), (80, true, 16), (81, true, 16), (82, true, 16), (84, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
