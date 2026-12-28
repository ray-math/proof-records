import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse9)
    (cert := [(0, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 160), (9, true, 22), (10, true, 22), (13, true, 2), (14, true, 12), (15, true, 2), (16, true, 16), (17, true, 6), (18, true, 10), (25, true, 6), (26, true, 10), (34, true, 16), (37, true, 4), (38, true, 12), (39, true, 160), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 182), (48, true, 16), (49, true, 22), (50, true, 22), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 16), (57, true, 22), (60, true, 16), (64, true, 16), (65, true, 16), (68, true, 16), (71, true, 16), (74, true, 4), (75, true, 6), (77, true, 6), (79, true, 16), (84, true, 16), (94, true, 16), (96, true, 16), (97, true, 16), (98, true, 22), (101, true, 16), (103, true, 22), (104, true, 22), (106, true, 16), (110, true, 5), (111, true, 6), (112, true, 22), (113, true, 22), (114, true, 22), (116, false, 160), (117, true, 22), (118, true, 22), (119, true, 22), (120, true, 204), (121, true, 22), (122, true, 44), (123, true, 44), (124, true, 22), (125, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse9)
    (cert := [(1, true, 12), (2, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (10, true, 12), (11, true, 12), (12, true, 22), (14, true, 4), (16, true, 4), (19, true, 4), (20, true, 12), (21, true, 12), (22, true, 8), (23, true, 2), (24, true, 4), (27, true, 12), (28, true, 6), (29, true, 12), (30, true, 4), (31, true, 12), (32, true, 10), (33, true, 12), (35, true, 4), (36, true, 4), (40, true, 12), (41, true, 420), (47, true, 4), (56, true, 4), (58, true, 34), (59, true, 4), (61, true, 34), (62, true, 34), (63, true, 4), (66, true, 4), (67, true, 4), (69, true, 34), (70, true, 4), (72, true, 34), (73, true, 34), (76, true, 4), (78, true, 4), (80, true, 12), (81, true, 12), (82, true, 10), (83, true, 4), (85, true, 6), (86, true, 12), (87, true, 12), (88, true, 4), (89, true, 2), (90, true, 12), (91, true, 12), (92, true, 8), (93, true, 4), (95, true, 4), (97, true, 4), (99, true, 68), (100, true, 4), (102, true, 68), (105, true, 68), (107, true, 4), (108, true, 4), (109, true, 13), (113, true, 12), (114, true, 12), (116, true, 12), (117, false, 420)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
