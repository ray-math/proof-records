import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse4)
    (cert := [(0, true, 190), (1, true, 190), (2, true, 190), (3, true, 190), (6, true, 190), (7, true, 190), (8, true, 190), (9, true, 190), (12, true, 60), (13, true, 95), (14, true, 95), (15, true, 95), (17, true, 60), (18, true, 60), (30, true, 190), (31, true, 190), (32, true, 60), (35, true, 60), (36, true, 190), (37, true, 95), (38, true, 190), (39, true, 95), (40, true, 95), (41, true, 40), (42, true, 20), (43, true, 60), (45, true, 60), (47, true, 60), (49, true, 60), (51, true, 114), (52, true, 114), (53, true, 57), (54, true, 95), (55, true, 95), (56, true, 95), (58, true, 190), (59, true, 114), (60, true, 114), (61, true, 57), (62, true, 19), (63, true, 209), (65, true, 60), (68, true, 10), (69, true, 50), (71, true, 60), (72, true, 60), (75, true, 60), (77, true, 10), (78, true, 10), (79, true, 30), (80, true, 10), (82, true, 60), (85, true, 60), (86, true, 60), (88, true, 60), (90, true, 60), (91, true, 35), (95, true, 190), (96, true, 190), (97, true, 190), (98, true, 190), (99, true, 130), (100, true, 190), (101, true, 190), (105, true, 190), (106, true, 190), (109, false, 60), (111, true, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse4)
    (cert := [(0, true, 190), (2, true, 190), (3, true, 190), (5, true, 190), (6, true, 190), (7, true, 190), (8, true, 190), (9, true, 190), (10, true, 60), (13, true, 95), (14, true, 95), (15, true, 95), (17, true, 60), (18, true, 20), (19, true, 10), (20, true, 30), (28, true, 190), (29, true, 190), (33, true, 60), (34, true, 60), (36, true, 190), (37, true, 95), (38, true, 190), (39, true, 95), (40, true, 95), (41, true, 60), (43, true, 60), (44, true, 60), (46, true, 60), (50, true, 60), (51, true, 114), (52, true, 114), (53, true, 57), (54, true, 114), (55, true, 114), (56, true, 57), (57, true, 19), (58, true, 209), (59, true, 95), (60, true, 95), (61, true, 95), (63, true, 190), (64, true, 60), (67, true, 50), (69, true, 10), (70, true, 60), (73, true, 40), (74, true, 20), (76, true, 60), (79, true, 50), (80, true, 10), (81, true, 60), (84, true, 60), (87, true, 60), (88, true, 60), (90, true, 60), (91, true, 35), (93, true, 130), (95, true, 190), (97, true, 190), (98, true, 190), (99, true, 190), (100, true, 190), (101, true, 190), (105, true, 190), (106, true, 190), (109, false, 60), (110, true, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse4)
    (cert := [(21, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (93, true, 1), (94, true, 1), (100, true, 1), (107, false, 1), (109, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse4)
    (cert := [(2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (11, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (20, true, 5), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 5), (33, true, 5), (35, true, 5), (36, true, 20), (37, true, 10), (38, true, 20), (39, true, 10), (40, true, 10), (41, true, 5), (43, true, 5), (44, true, 5), (47, true, 5), (48, true, 5), (51, true, 12), (52, true, 12), (53, true, 6), (54, true, 12), (55, true, 12), (56, true, 6), (57, true, 2), (58, true, 22), (59, true, 10), (60, true, 10), (61, true, 10), (63, true, 20), (66, true, 5), (69, true, 5), (70, true, 5), (73, true, 5), (75, true, 5), (80, true, 5), (83, true, 5), (84, true, 5), (87, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 20), (93, true, 20), (97, true, 15), (98, true, 20), (99, true, 20), (100, true, 20), (101, true, 20), (105, true, 20), (106, true, 20), (108, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

