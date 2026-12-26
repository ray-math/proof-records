import ProofLab.Erdos1011SparseS10A5L5KeyR255J101T2R255J101T2Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse4)
    (cert := [(2, true, 17), (4, true, 17), (5, true, 24), (7, true, 7), (8, true, 24), (11, true, 14), (13, true, 10), (14, true, 7), (15, true, 24), (16, true, 24), (17, true, 24), (20, true, 4), (21, true, 14), (22, true, 10), (23, true, 4), (24, true, 5), (25, true, 5), (26, true, 5), (28, true, 24), (29, true, 4), (30, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (42, true, 24), (43, true, 24), (45, true, 24), (46, true, 4), (47, true, 5), (48, true, 9), (49, true, 19), (50, true, 5), (51, true, 19), (52, true, 14), (54, true, 10), (56, true, 18), (57, true, 15), (60, true, 9), (61, true, 1), (62, true, 24), (64, true, 4), (68, true, 20), (69, true, 8), (70, true, 24), (71, true, 4), (75, true, 20), (76, true, 8), (78, true, 5), (79, true, 19), (80, true, 9), (81, true, 10), (86, true, 10), (87, true, 1), (88, true, 4), (90, true, 10), (91, true, 5), (93, true, 5), (94, true, 9), (96, true, 24), (97, true, 24), (98, true, 10), (99, true, 14), (100, true, 24), (104, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse4)
    (cert := [(36, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (102, false, 1), (103, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse4)
    (cert := [(0, true, 5), (1, true, 10), (3, true, 10), (4, true, 5), (6, true, 5), (9, true, 10), (10, true, 10), (12, true, 5), (17, true, 10), (18, true, 10), (19, true, 10), (22, true, 10), (23, true, 20), (27, true, 10), (28, true, 10), (29, true, 10), (31, true, 110), (38, true, 10), (44, true, 30), (48, true, 15), (49, true, 15), (51, true, 11), (52, true, 11), (53, true, 8), (56, true, 15), (57, true, 15), (59, true, 5), (60, true, 5), (63, true, 30), (67, true, 30), (70, true, 30), (73, true, 10), (74, true, 10), (77, true, 10), (78, true, 11), (79, true, 11), (80, true, 8), (82, true, 1), (83, true, 1), (94, true, 15), (95, true, 10), (98, true, 10), (100, true, 10), (102, true, 10), (103, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J101t2_sparse4)
    (cert := [(0, true, 15), (1, true, 18), (3, true, 18), (4, true, 15), (6, true, 3), (9, true, 10), (10, true, 18), (12, true, 3), (15, true, 8), (16, true, 12), (17, true, 18), (18, true, 18), (19, true, 6), (22, true, 18), (24, true, 4), (25, true, 4), (26, true, 4), (29, true, 18), (30, true, 4), (32, true, 18), (33, true, 4), (34, true, 4), (35, true, 4), (37, true, 14), (38, true, 18), (45, true, 18), (47, true, 4), (48, true, 14), (49, true, 6), (50, true, 2), (51, true, 14), (52, true, 8), (55, true, 8), (56, true, 14), (58, true, 8), (60, true, 8), (65, true, 18), (66, true, 18), (72, true, 18), (73, true, 18), (78, true, 6), (79, true, 8), (80, true, 8), (81, true, 8), (84, true, 6), (85, true, 2), (89, true, 4), (90, true, 8), (92, true, 4), (93, true, 4), (94, true, 5), (95, true, 18), (98, true, 18), (100, true, 18), (102, true, 32), (103, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

