import ProofLab.Erdos1011SparseS8L5KeyR253J101T3R253J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R253J101t3_sparse0)
    (cert := [(0, true, 17), (2, true, 7), (4, true, 4), (5, true, 7), (6, true, 8), (7, true, 10), (8, true, 14), (9, true, 1), (10, true, 6), (11, true, 2), (13, true, 3), (15, true, 61), (18, true, 1), (20, true, 8), (21, true, 3), (23, true, 14), (26, true, 1), (28, true, 8), (29, true, 3), (32, true, 14), (33, true, 1), (34, true, 5), (35, true, 3), (36, true, 4), (37, true, 10), (39, true, 14), (40, true, 3), (41, true, 63), (44, true, 1), (46, true, 1), (48, true, 8), (50, true, 9), (52, true, 8), (54, true, 3), (56, true, 3), (58, true, 3), (59, true, 1), (60, true, 1), (61, true, 8), (64, true, 9), (66, true, 8), (68, true, 3), (70, true, 3), (71, true, 3), (74, true, 1), (77, true, 15), (79, true, 8), (83, true, 9), (87, true, 8), (89, true, 3), (92, true, 3), (94, true, 3), (96, true, 7), (97, true, 3), (98, true, 17), (99, true, 18), (100, true, 18), (101, true, 18), (102, true, 6), (103, true, 3), (104, true, 8), (105, true, 1), (106, false, 61), (107, false, 63)])
    (bcert := [(110, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R253J101t3_sparse0)
    (cert := [(0, true, 228), (2, true, 154), (4, true, 115), (5, true, 154), (6, true, 52), (7, true, 193), (8, true, 189), (9, true, 2), (10, true, 37), (12, true, 39), (15, true, 232), (17, true, 2), (20, true, 37), (21, true, 39), (23, true, 204), (25, true, 2), (28, true, 37), (29, true, 39), (32, true, 204), (33, true, 2), (34, true, 37), (36, true, 11), (37, true, 193), (38, true, 15), (39, true, 189), (40, true, 39), (42, true, 152), (43, true, 2), (45, true, 2), (47, true, 37), (49, true, 39), (51, true, 37), (53, true, 39), (55, true, 39), (57, true, 39), (59, true, 2), (60, true, 2), (61, true, 37), (63, true, 39), (66, true, 37), (68, true, 39), (69, true, 35), (70, true, 4), (71, true, 39), (73, true, 2), (75, true, 142), (78, true, 64), (79, true, 37), (82, true, 31), (83, true, 8), (86, true, 37), (90, true, 39), (91, true, 39), (93, true, 33), (95, true, 6), (96, true, 102), (97, true, 24), (98, true, 228), (99, true, 230), (100, true, 230), (101, true, 230), (102, true, 152), (103, true, 39), (104, true, 37), (105, true, 2), (106, false, 232), (107, true, 152)])
    (bcert := [(110, false, 11), (118, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R253J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R253J101t3_sparse0)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 3), (4, true, 2), (6, true, 3), (7, true, 5), (8, true, 6), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 17), (16, true, 3), (19, true, 3), (21, true, 2), (24, true, 6), (27, true, 3), (29, true, 2), (31, true, 1), (32, true, 6), (35, true, 3), (36, true, 1), (37, true, 5), (39, true, 6), (40, true, 2), (41, true, 28), (48, true, 3), (50, true, 3), (52, true, 3), (54, true, 2), (56, true, 2), (58, true, 2), (62, true, 3), (63, true, 3), (65, true, 3), (67, true, 2), (69, true, 2), (71, true, 1), (72, true, 1), (77, true, 6), (80, true, 3), (84, true, 3), (85, true, 3), (89, true, 2), (91, true, 2), (94, true, 2), (96, true, 3), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 2), (102, true, 3), (103, true, 2), (104, true, 3), (106, true, 3), (107, false, 1), (108, false, 17), (109, false, 28)])
    (bcert := [(110, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R253J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 253 101 3 ++ [⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R253J101t3_sparse0)
    (cert := [(0, true, 12), (2, true, 8), (3, true, 2), (4, true, 6), (6, true, 2), (7, true, 10), (8, true, 10), (10, true, 2), (12, true, 2), (14, true, 4), (16, true, 8), (19, true, 2), (22, true, 2), (24, true, 10), (27, true, 2), (30, true, 2), (32, true, 10), (34, true, 2), (36, true, 2), (37, true, 8), (39, true, 10), (40, true, 2), (42, true, 8), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (69, true, 2), (72, true, 2), (75, true, 8), (76, true, 2), (81, true, 2), (82, true, 2), (85, true, 2), (88, true, 2), (91, true, 2), (95, true, 2), (96, true, 5), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 2), (102, true, 8), (103, true, 2), (104, true, 2), (106, true, 8), (108, false, 4), (109, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

