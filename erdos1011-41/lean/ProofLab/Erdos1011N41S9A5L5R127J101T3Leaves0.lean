import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse0)
    (cert := [(1, true, 84), (2, true, 240), (3, true, 100), (4, true, 80), (5, true, 304), (6, true, 204), (7, true, 224), (8, true, 330), (9, true, 16), (10, true, 4), (11, true, 20), (12, true, 324), (14, true, 284), (15, true, 20), (17, true, 26), (18, true, 26), (19, true, 20), (20, true, 26), (21, true, 20), (22, true, 304), (24, true, 304), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (31, true, 304), (32, true, 304), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 16), (37, true, 4), (38, true, 20), (39, true, 20), (41, true, 5854), (42, true, 26), (43, true, 5220), (45, true, 26), (46, true, 20), (47, true, 26), (49, true, 20), (50, true, 608), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 20), (57, true, 20), (58, true, 608), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 608), (64, true, 20), (66, true, 608), (68, true, 1242), (71, true, 20), (72, true, 20), (74, true, 20), (75, true, 20), (77, true, 226), (78, true, 278), (79, true, 156), (81, true, 608), (82, true, 278), (83, true, 278), (84, true, 104), (85, true, 20), (86, true, 52), (88, true, 298), (89, true, 298), (90, true, 64), (91, true, 52), (92, true, 608), (94, true, 20), (95, true, 608), (97, true, 1242), (99, true, 20), (100, true, 20), (101, true, 20), (102, true, 20), (104, true, 608), (105, true, 20), (107, true, 608), (109, true, 1242), (110, true, 20), (111, true, 20), (112, true, 20), (113, true, 20), (115, true, 304), (116, true, 304), (117, true, 1242), (119, true, 20), (120, true, 1242), (122, true, 20), (126, true, 26), (127, true, 291), (128, true, 324), (129, true, 40), (130, true, 324), (131, true, 324), (132, true, 324), (133, true, 304), (134, true, 20), (135, false, 608), (136, false, 20), (137, false, 1242), (138, false, 20), (140, false, 20), (141, false, 5854), (142, false, 608), (143, false, 5220)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse0)
    (cert := [(0, true, 1936), (2, true, 3960), (3, true, 1080), (4, true, 1212), (5, true, 3768), (6, true, 2688), (7, true, 2556), (8, true, 2510), (10, true, 192), (11, true, 192), (12, true, 2024), (13, true, 3960), (16, true, 192), (17, true, 738), (18, true, 738), (19, true, 192), (20, true, 738), (21, true, 192), (22, true, 1552), (23, true, 1108), (24, true, 3324), (25, true, 192), (26, true, 192), (27, true, 192), (28, true, 192), (29, true, 192), (30, true, 2216), (32, true, 3768), (33, true, 192), (34, true, 192), (35, true, 192), (37, true, 192), (38, true, 192), (39, true, 636), (40, true, 444), (41, true, 44692), (42, true, 738), (44, true, 3768), (45, true, 738), (46, true, 192), (47, true, 738), (48, true, 64270), (49, true, 192), (51, true, 5984), (52, true, 192), (53, true, 192), (54, true, 192), (56, true, 192), (57, true, 192), (58, true, 5984), (59, true, 192), (60, true, 192), (61, true, 192), (62, true, 192), (63, true, 5984), (65, true, 192), (67, true, 5984), (69, true, 12262), (70, true, 192), (72, true, 516), (73, true, 120), (74, true, 192), (75, true, 192), (76, true, 444), (77, true, 3030), (78, true, 3030), (79, true, 956), (80, true, 5984), (82, true, 3030), (83, true, 3030), (84, true, 956), (85, true, 192), (87, true, 1476), (88, true, 3222), (89, true, 3222), (90, true, 572), (91, true, 1476), (93, true, 5984), (94, true, 192), (96, true, 5984), (98, true, 12262), (99, true, 192), (100, true, 636), (101, true, 192), (102, true, 192), (103, true, 444), (104, true, 5984), (105, true, 192), (106, true, 2660), (108, true, 3324), (109, true, 12262), (110, true, 192), (111, true, 636), (112, true, 192), (113, true, 192), (114, true, 444), (115, true, 5984), (117, true, 12262), (118, true, 576), (119, true, 60), (121, true, 12262), (123, true, 636), (124, true, 444), (125, true, 444), (126, true, 294), (127, true, 2401), (129, true, 3960), (130, true, 3960), (131, true, 3960), (132, true, 3960), (133, true, 3768), (134, true, 192), (135, false, 5984), (136, false, 192), (137, false, 12262), (138, false, 192), (140, false, 192), (141, false, 44692), (142, false, 5984), (143, true, 3768), (144, false, 64270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
