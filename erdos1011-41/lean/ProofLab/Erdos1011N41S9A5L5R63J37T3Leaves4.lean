import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse4)
    (cert := [(0, true, 99), (2, true, 96), (4, true, 99), (5, true, 87), (6, true, 87), (8, true, 9), (9, true, 96), (11, true, 240), (12, true, 3), (14, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (24, true, 3), (30, true, 3), (32, true, 3), (33, true, 3), (34, true, 56), (35, true, 112), (37, true, 56), (38, true, 112), (40, true, 84), (41, true, 84), (42, true, 3), (46, true, 96), (47, true, 96), (48, true, 48), (51, true, 96), (55, true, 3), (56, true, 1248), (57, true, 96), (59, true, 777), (61, true, 3), (68, true, 3), (70, true, 3), (71, true, 3), (72, true, 168), (74, true, 168), (76, true, 168), (77, true, 3), (81, true, 336), (85, true, 3), (87, true, 3), (88, true, 3), (89, true, 168), (91, true, 112), (92, true, 56), (94, true, 168), (95, true, 3), (99, true, 336), (103, true, 3), (104, true, 3), (105, true, 3), (108, true, 56), (109, true, 224), (110, true, 224), (113, true, 336), (114, true, 224), (115, true, 56), (117, true, 224), (119, true, 125), (120, true, 125), (123, true, 504), (125, true, 3), (127, true, 336), (129, true, 48), (130, true, 96), (131, true, 96), (132, true, 96), (134, true, 3), (135, true, 168), (138, true, 99), (139, true, 12), (141, true, 3), (143, false, 3), (144, false, 3), (145, false, 1248), (146, true, 96), (148, false, 777)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse4)
    (cert := [(0, true, 714), (1, true, 693), (3, true, 462), (4, true, 714), (5, true, 147), (7, true, 420), (8, true, 546), (9, true, 273), (10, true, 231), (11, true, 1421), (12, true, 21), (13, true, 21), (15, true, 21), (16, true, 292), (17, true, 21), (18, true, 21), (19, true, 21), (21, true, 21), (23, true, 21), (25, true, 21), (26, true, 292), (27, true, 21), (28, true, 21), (29, true, 21), (31, true, 21), (36, true, 292), (39, true, 21), (43, true, 292), (44, true, 21), (45, true, 292), (46, true, 693), (47, true, 401), (48, true, 693), (49, true, 109), (50, true, 109), (51, true, 401), (52, true, 21), (53, true, 21), (54, true, 21), (56, true, 11254), (57, true, 693), (58, true, 21), (60, true, 714), (62, true, 3404), (63, true, 21), (64, true, 292), (65, true, 21), (66, true, 21), (67, true, 21), (69, true, 21), (73, true, 292), (75, true, 21), (78, true, 292), (79, true, 21), (80, true, 292), (81, true, 2406), (82, true, 21), (83, true, 21), (84, true, 21), (86, true, 21), (90, true, 292), (93, true, 21), (96, true, 292), (97, true, 21), (98, true, 292), (99, true, 2406), (100, true, 21), (101, true, 21), (102, true, 21), (104, true, 21), (106, true, 292), (107, true, 693), (108, true, 693), (110, true, 28), (111, true, 700), (112, true, 292), (113, true, 2406), (114, true, 693), (115, true, 693), (116, true, 714), (117, true, 14), (118, true, 21), (121, true, 714), (122, true, 714), (124, true, 686), (126, true, 292), (127, true, 2406), (128, true, 21), (132, true, 2406), (133, true, 21), (136, true, 146), (137, true, 911), (138, true, 714), (139, true, 714), (140, true, 693), (142, true, 21), (143, false, 21), (145, false, 11254), (146, true, 693), (148, true, 714), (149, false, 3404)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
