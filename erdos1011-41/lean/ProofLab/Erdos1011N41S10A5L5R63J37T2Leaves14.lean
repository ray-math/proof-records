import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1061, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse14)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 6), (5, true, 8), (6, true, 6), (8, true, 2), (10, true, 2), (11, true, 6), (12, true, 8), (13, true, 6), (14, true, 2), (15, true, 8), (19, true, 2), (20, true, 2), (23, true, 2), (28, true, 2), (36, true, 2), (39, true, 2), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (47, true, 2), (50, true, 2), (53, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (67, true, 2), (77, true, 2), (78, true, 2), (81, true, 2), (85, true, 2), (87, true, 2), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 6), (98, true, 2), (100, true, 2), (102, true, 8), (104, true, 2), (105, true, 6), (107, true, 2), (110, true, 1), (111, true, 3), (112, true, 2), (113, true, 8), (114, true, 8), (116, true, 16), (117, true, 8), (119, true, 16), (120, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse14)
    (cert := [(2, true, 84), (3, true, 84), (4, true, 84), (7, true, 84), (9, true, 84), (12, true, 84), (16, true, 84), (17, true, 154), (18, true, 24), (20, true, 24), (21, true, 12), (22, true, 12), (24, true, 84), (25, true, 84), (26, true, 14), (27, true, 56), (29, true, 24), (30, true, 84), (31, true, 70), (32, true, 84), (33, true, 84), (34, true, 84), (35, true, 70), (37, true, 24), (38, true, 24), (40, true, 84), (45, true, 84), (46, true, 24), (48, true, 2940), (49, true, 24), (51, true, 238), (52, true, 24), (54, true, 238), (55, true, 238), (56, true, 24), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 84), (63, true, 84), (64, true, 28), (65, true, 42), (66, true, 24), (68, true, 84), (69, true, 14), (70, true, 84), (71, true, 14), (72, true, 42), (73, true, 84), (74, true, 84), (75, true, 70), (76, true, 24), (78, true, 24), (79, true, 238), (80, true, 24), (82, true, 238), (83, true, 238), (84, true, 24), (86, true, 24), (88, true, 12), (90, true, 12), (99, true, 476), (101, true, 24), (103, true, 476), (106, true, 476), (107, true, 24), (108, true, 24), (109, true, 95), (113, true, 84), (114, true, 84), (116, true, 84), (118, true, 84), (119, false, 2940)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
