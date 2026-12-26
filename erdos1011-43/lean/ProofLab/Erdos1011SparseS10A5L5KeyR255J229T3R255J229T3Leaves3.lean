import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T3R255J229T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t3_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (17, true, 10), (20, true, 10), (22, true, 40), (27, true, 70), (34, true, 120), (35, true, 120), (36, true, 10), (38, true, 10), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 10), (48, true, 10), (50, true, 10), (53, true, 10), (54, true, 10), (56, true, 6), (57, true, 6), (58, true, 3), (59, true, 6), (60, true, 6), (61, true, 3), (62, true, 1), (63, true, 11), (64, true, 5), (65, true, 5), (66, true, 5), (68, true, 10), (71, true, 10), (75, true, 10), (78, true, 10), (80, true, 10), (84, true, 10), (88, true, 10), (90, true, 10), (92, true, 10), (94, true, 10), (98, true, 10), (101, true, 5), (104, true, 10), (105, true, 40), (106, true, 30), (107, true, 80), (108, true, 80), (109, true, 10), (110, true, 10), (111, true, 120), (113, false, 40), (115, false, 70), (116, false, 10), (117, true, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t3_sparse3)
    (cert := [(22, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (105, true, 1), (106, true, 1), (111, true, 1), (113, false, 1), (116, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t3_sparse3)
    (cert := [(1, true, 40), (2, true, 40), (3, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (11, true, 14), (13, true, 20), (14, true, 20), (15, true, 20), (18, true, 14), (19, true, 12), (21, true, 2), (28, true, 40), (29, true, 40), (30, true, 40), (31, true, 14), (36, true, 14), (39, true, 14), (40, true, 20), (41, true, 20), (42, true, 20), (45, true, 14), (46, true, 14), (50, true, 2), (51, true, 12), (52, true, 14), (55, true, 14), (56, true, 24), (57, true, 24), (58, true, 12), (59, true, 20), (60, true, 20), (61, true, 20), (63, true, 40), (64, true, 24), (65, true, 24), (66, true, 12), (67, true, 4), (68, true, 44), (70, true, 4), (72, true, 10), (74, true, 4), (77, true, 10), (79, true, 14), (81, true, 2), (83, true, 12), (85, true, 4), (86, true, 10), (89, true, 14), (91, true, 14), (93, true, 14), (95, true, 14), (100, true, 14), (101, true, 7), (103, true, 13), (104, true, 40), (107, true, 40), (108, true, 26), (109, true, 40), (110, true, 40), (111, true, 40), (112, true, 40), (115, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t3_sparse3)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 4), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 4), (20, true, 4), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (31, true, 4), (37, true, 4), (38, true, 4), (40, true, 5), (41, true, 5), (42, true, 5), (44, true, 4), (47, true, 4), (49, true, 2), (50, true, 2), (52, true, 4), (54, true, 4), (56, true, 6), (57, true, 6), (58, true, 3), (59, true, 5), (60, true, 5), (61, true, 5), (63, true, 10), (64, true, 6), (65, true, 6), (66, true, 3), (67, true, 1), (68, true, 11), (69, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (79, true, 4), (82, true, 4), (87, true, 4), (89, true, 4), (91, true, 4), (93, true, 4), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (102, true, 4), (103, true, 1), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (110, true, 10), (111, true, 6), (114, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

