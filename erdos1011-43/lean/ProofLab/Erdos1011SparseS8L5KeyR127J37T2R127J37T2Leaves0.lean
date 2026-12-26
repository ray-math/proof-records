import ProofLab.Erdos1011SparseS8L5KeyR127J37T2R127J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (5, true, 32), (7, true, 8), (8, true, 8), (9, true, 8), (11, true, 8), (12, true, 32), (13, true, 2), (15, true, 1), (18, true, 32), (19, true, 40), (31, true, 8), (32, true, 1), (33, true, 8), (34, true, 8), (37, true, 8), (38, true, 8), (39, true, 1), (40, true, 1), (41, true, 4), (43, true, 7), (45, true, 8), (46, true, 8), (47, true, 8), (49, true, 8), (51, true, 8), (55, true, 8), (57, true, 4), (58, true, 6), (65, true, 4), (66, true, 1), (67, true, 8), (68, true, 7), (80, false, 32), (81, false, 40)])
    (bcert := [(230, false, 1), (236, false, 1), (244, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse0)
    (cert := [(5, true, 1), (7, true, 1), (9, true, 2), (10, true, 1), (18, true, 1), (20, true, 2), (21, true, 2), (80, false, 1), (81, true, 2), (82, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse0)
    (cert := [(0, true, 80), (2, true, 15), (4, true, 57), (5, true, 125), (8, true, 72), (9, true, 72), (11, true, 72), (13, true, 20), (15, true, 31), (16, true, 8), (17, true, 8), (18, true, 45), (22, true, 72), (23, true, 80), (24, true, 149), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 61), (32, true, 31), (33, true, 61), (35, true, 15), (36, true, 15), (37, true, 61), (38, true, 30), (39, true, 31), (40, true, 31), (41, true, 72), (42, true, 10), (43, true, 41), (44, true, 4), (45, true, 61), (46, true, 30), (47, true, 30), (48, true, 4), (50, true, 30), (52, true, 15), (53, true, 15), (54, true, 30), (56, true, 4), (59, true, 92), (60, true, 4), (61, true, 3), (62, true, 1), (63, true, 4), (64, true, 4), (65, true, 15), (66, true, 31), (67, true, 80), (68, true, 49), (69, true, 72), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, false, 45), (82, true, 152), (84, false, 149)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 4), (1289, false, 4), (1316, false, 4), (1318, false, 4), (1324, false, 4), (1326, false, 4), (1332, false, 4), (1334, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (4, true, 1), (5, true, 2), (6, true, 4), (9, true, 4), (11, true, 4), (14, true, 1), (18, true, 1), (22, true, 4), (23, true, 4), (25, true, 4), (31, true, 3), (32, true, 1), (33, true, 3), (35, true, 1), (36, true, 1), (37, true, 3), (38, true, 2), (39, true, 1), (40, true, 1), (42, true, 2), (43, true, 3), (45, true, 3), (46, true, 2), (47, true, 2), (50, true, 2), (52, true, 1), (53, true, 1), (54, true, 2), (57, true, 4), (65, true, 1), (66, true, 1), (67, true, 4), (69, true, 4), (80, false, 1), (82, true, 8), (84, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

