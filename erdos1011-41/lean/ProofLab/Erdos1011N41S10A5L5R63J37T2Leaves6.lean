import ProofLab.Erdos1011N41S10A5L5R63J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse6)
    (cert := [(0, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (10, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 110), (16, true, 12), (17, true, 6), (19, true, 12), (21, true, 6), (23, true, 18), (25, true, 10), (26, true, 60), (27, true, 60), (28, true, 10), (29, true, 30), (31, true, 18), (32, true, 60), (33, true, 60), (35, true, 20), (36, true, 30), (37, true, 60), (38, true, 60), (39, true, 50), (40, true, 18), (44, true, 18), (53, true, 18), (55, true, 2178), (59, true, 18), (61, true, 170), (62, true, 18), (66, true, 170), (68, true, 170), (69, true, 18), (72, true, 18), (73, true, 6), (75, true, 12), (76, true, 50), (77, true, 60), (78, true, 60), (79, true, 18), (81, true, 60), (82, true, 60), (83, true, 40), (84, true, 10), (85, true, 60), (87, true, 60), (88, true, 50), (90, true, 18), (93, true, 6), (94, true, 12), (96, true, 170), (97, true, 18), (100, true, 170), (102, true, 170), (103, true, 18), (106, true, 18), (108, true, 18), (111, true, 340), (112, true, 18), (117, true, 340), (119, true, 340), (121, true, 18), (124, true, 18), (125, true, 67), (129, true, 60), (138, false, 2178)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t2_sparse6)
    (cert := [(1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 120), (11, true, 22), (13, true, 22), (18, true, 12), (20, true, 10), (22, true, 2), (24, true, 12), (26, true, 8), (30, true, 12), (34, true, 8), (38, true, 8), (41, true, 4), (42, true, 8), (43, true, 12), (45, true, 98), (46, true, 22), (47, true, 22), (48, true, 142), (49, true, 22), (50, true, 22), (51, true, 22), (52, true, 120), (54, true, 12), (56, true, 142), (57, true, 120), (58, true, 12), (60, true, 8), (63, true, 12), (64, true, 2), (65, true, 6), (67, true, 8), (69, true, 8), (70, true, 4), (71, true, 12), (74, true, 12), (78, true, 8), (80, true, 12), (83, true, 8), (86, true, 6), (89, true, 2), (91, true, 12), (92, true, 12), (95, true, 8), (98, true, 12), (99, true, 8), (101, true, 8), (104, true, 12), (105, true, 12), (107, true, 2), (109, true, 10), (110, true, 30), (113, true, 12), (114, true, 12), (115, true, 14), (116, true, 4), (118, true, 18), (120, true, 12), (122, true, 2), (123, true, 10), (126, true, 8), (127, true, 2), (128, true, 1), (129, true, 22), (130, true, 22), (131, true, 22), (133, false, 98), (134, true, 22), (135, true, 164), (136, true, 44), (137, true, 142), (138, true, 142), (139, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
