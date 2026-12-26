import ProofLab.Erdos1011SparseS8L5KeyR125J37T3R125J37T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse1)
    (cert := [(1, true, 3), (3, true, 1), (4, true, 1), (6, true, 1), (10, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 4), (23, true, 4), (31, true, 22), (33, true, 6), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 6), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 14), (51, true, 4), (53, true, 4), (58, true, 3), (59, true, 3), (66, true, 3), (67, true, 1), (69, true, 4), (70, true, 4), (93, true, 4), (94, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse1)
    (cert := [(0, true, 18), (2, true, 26), (3, true, 26), (6, true, 47), (7, true, 1), (8, true, 3), (10, true, 41), (11, true, 19), (12, true, 38), (13, true, 28), (14, true, 38), (18, true, 3), (19, true, 6), (20, true, 3), (23, true, 38), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 6), (28, true, 5), (29, true, 1), (30, true, 6), (32, true, 38), (36, true, 32), (37, true, 44), (38, true, 35), (39, true, 41), (41, true, 3), (46, true, 38), (47, true, 38), (48, true, 3), (49, true, 3), (50, true, 6), (51, true, 20), (52, true, 12), (53, true, 44), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 3), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 6), (65, true, 3), (67, true, 38), (68, true, 44), (69, true, 47), (70, true, 38), (71, true, 3), (72, true, 6), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 6), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 6), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, false, 6), (93, true, 38), (94, true, 38)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1256, false, 3), (1260, false, 3), (1268, false, 3), (1284, false, 3), (1288, false, 3), (1316, false, 3), (1324, false, 3), (1332, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse1)
    (cert := [(0, true, 8), (5, true, 8), (6, true, 2), (9, true, 6), (10, true, 8), (12, true, 8), (14, true, 8), (17, true, 2), (21, true, 8), (22, true, 8), (34, true, 2), (35, true, 6), (36, true, 2), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 2), (41, true, 2), (44, true, 2), (45, true, 6), (46, true, 6), (47, true, 6), (51, true, 2), (52, true, 6), (53, true, 8), (60, true, 2), (66, true, 1), (67, true, 7), (68, true, 8), (69, true, 6), (70, true, 8), (92, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

