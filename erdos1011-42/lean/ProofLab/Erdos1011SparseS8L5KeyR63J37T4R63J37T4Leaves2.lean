import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse2)
    (cert := [(0, true, 1), (2, true, 9), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (11, true, 5), (12, true, 5), (14, true, 5), (20, true, 20), (21, true, 10), (22, true, 10), (23, true, 15), (26, true, 10), (28, true, 4), (31, true, 6), (38, true, 10), (41, true, 5), (42, true, 10), (43, true, 6), (46, true, 15), (51, true, 10), (53, true, 5), (54, true, 10), (55, true, 10), (57, true, 6), (60, true, 4), (61, true, 2), (62, true, 8), (64, true, 8), (66, true, 1), (69, true, 1), (70, true, 1), (71, true, 4), (76, true, 10), (78, true, 10), (82, false, 6), (85, true, 20), (86, true, 5), (87, true, 10), (88, true, 5), (89, true, 4), (91, false, 10), (92, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse2)
    (cert := [(0, true, 24), (3, true, 24), (5, true, 2), (6, true, 22), (8, true, 20), (10, true, 2), (11, true, 10), (12, true, 10), (13, true, 2), (14, true, 10), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 76), (21, true, 22), (22, true, 22), (24, true, 22), (25, true, 2), (26, true, 24), (29, true, 2), (31, true, 22), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 54), (42, true, 32), (43, true, 22), (45, true, 12), (47, true, 20), (48, true, 2), (49, true, 12), (52, true, 8), (53, true, 14), (54, true, 18), (55, true, 20), (57, true, 22), (59, true, 2), (60, true, 12), (61, true, 10), (62, true, 32), (64, true, 12), (65, true, 2), (66, true, 12), (67, true, 2), (68, true, 2), (69, true, 10), (70, true, 10), (73, true, 1), (76, true, 24), (77, true, 24), (78, true, 22), (79, true, 2), (82, false, 22), (83, false, 2), (85, true, 76), (86, true, 12), (87, true, 22), (88, true, 14), (90, false, 2), (91, false, 54), (92, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse2)
    (cert := [(0, true, 2396), (3, true, 2712), (5, true, 306), (6, true, 2406), (8, true, 2038), (9, true, 254), (10, true, 368), (11, true, 418), (12, true, 418), (13, true, 306), (14, true, 418), (15, true, 316), (16, true, 52), (17, true, 306), (18, true, 52), (19, true, 368), (20, true, 2406), (21, true, 2090), (22, true, 1425), (24, true, 418), (25, true, 306), (26, true, 2396), (27, true, 316), (28, true, 2660), (29, true, 52), (30, true, 665), (35, true, 306), (36, true, 52), (37, true, 368), (39, true, 2406), (40, true, 1346), (41, true, 1672), (42, true, 836), (44, true, 665), (45, true, 836), (46, true, 1672), (48, true, 306), (50, true, 836), (53, true, 1978), (54, true, 530), (55, true, 1152), (58, true, 665), (59, true, 52), (61, true, 665), (63, true, 1425), (64, true, 1330), (65, true, 52), (66, true, 306), (67, true, 52), (68, true, 368), (72, true, 418), (73, true, 38), (74, true, 589), (76, true, 2458), (77, true, 2142), (78, true, 2090), (79, true, 52), (80, true, 254), (81, true, 316), (82, false, 665), (83, false, 52), (85, true, 2406), (86, true, 1672), (87, true, 1425), (88, true, 1978), (89, true, 2660), (90, false, 52), (91, true, 3752)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse2)
    (cert := [(0, true, 20), (1, true, 20), (5, true, 20), (6, true, 20), (11, true, 2), (12, true, 2), (14, true, 2), (20, true, 20), (21, true, 20), (22, true, 10), (24, true, 2), (26, true, 20), (30, true, 10), (32, true, 20), (33, true, 18), (34, true, 20), (41, true, 10), (42, true, 12), (44, true, 10), (45, true, 18), (47, true, 4), (49, true, 4), (53, true, 18), (54, true, 4), (56, true, 4), (58, true, 10), (60, true, 10), (62, true, 20), (64, true, 10), (72, true, 2), (73, true, 5), (75, true, 3), (76, true, 20), (77, true, 20), (78, true, 20), (82, false, 10), (85, true, 20), (86, true, 18), (87, true, 10), (88, true, 18), (90, true, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

