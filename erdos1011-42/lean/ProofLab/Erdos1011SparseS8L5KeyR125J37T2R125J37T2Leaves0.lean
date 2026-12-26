import ProofLab.Erdos1011SparseS8L5KeyR125J37T2R125J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse0)
    (cert := [(2, true, 4), (4, true, 4), (11, true, 36), (12, true, 4), (14, true, 4), (16, true, 14), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 9), (23, true, 11), (32, true, 6), (33, true, 4), (34, true, 27), (36, true, 9), (39, true, 27), (40, true, 32), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 6), (50, true, 24), (54, true, 9), (55, true, 23), (56, true, 18), (57, true, 14), (58, true, 4), (62, true, 15), (65, true, 6), (66, true, 3), (69, true, 2), (70, true, 4), (83, false, 50), (84, false, 11), (85, false, 32)])
    (bcert := [(110, false, 5), (118, false, 5), (236, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse0)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (20, true, 2), (29, true, 10), (31, true, 2), (35, true, 2), (37, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (48, true, 2), (49, true, 4), (62, true, 2), (67, true, 1), (68, true, 2), (83, false, 2), (85, true, 4), (86, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(248, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse0)
    (cert := [(0, true, 31), (2, true, 10), (5, true, 10), (6, true, 14), (8, true, 13), (10, true, 15), (11, true, 24), (12, true, 17), (14, true, 24), (17, true, 12), (18, true, 12), (21, true, 12), (22, true, 7), (23, true, 39), (26, true, 7), (27, true, 1), (28, true, 7), (30, true, 24), (33, true, 12), (34, true, 24), (35, true, 12), (36, true, 12), (37, true, 18), (38, true, 18), (41, true, 24), (42, true, 19), (45, true, 1), (51, true, 24), (52, true, 7), (53, true, 1), (54, true, 12), (55, true, 12), (56, true, 24), (58, true, 24), (60, true, 7), (62, true, 12), (63, true, 7), (64, true, 7), (66, true, 12), (68, true, 31), (69, true, 31), (70, true, 14), (71, true, 13), (72, true, 1), (73, true, 1), (74, true, 7), (75, true, 1), (76, true, 7), (77, true, 7), (78, true, 7), (79, true, 7), (80, true, 6), (81, true, 1), (82, true, 6), (83, false, 48), (84, false, 39), (85, true, 43), (86, true, 24)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1174, false, 5), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1252, false, 7), (1253, false, 7), (1256, false, 7), (1257, false, 7), (1260, false, 7), (1268, false, 7), (1272, false, 7), (1284, false, 7), (1285, false, 7), (1288, false, 7), (1289, false, 7), (1300, false, 7), (1304, false, 7), (1316, false, 7), (1324, false, 7), (1332, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse0)
    (cert := [(1, true, 6), (4, true, 6), (7, true, 6), (8, true, 1), (9, true, 22), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 6), (16, true, 4), (17, true, 5), (18, true, 5), (21, true, 5), (24, true, 35), (25, true, 29), (33, true, 5), (34, true, 14), (35, true, 1), (36, true, 5), (37, true, 1), (38, true, 13), (39, true, 1), (50, true, 4), (51, true, 6), (54, true, 5), (55, true, 21), (56, true, 10), (58, true, 6), (59, true, 4), (61, true, 5), (66, true, 5), (69, true, 35), (70, true, 6), (83, false, 36), (84, true, 35), (85, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

