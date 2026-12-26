import ProofLab.Erdos1011SparseS10A6L5StarKeyR125J101T2R125J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse0)
    (cert := [(3, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 70), (11, true, 20), (13, true, 20), (15, true, 20), (16, true, 6), (19, true, 6), (20, true, 20), (22, true, 20), (23, true, 10), (24, true, 20), (25, true, 20), (30, true, 540), (35, true, 6), (37, true, 6), (43, true, 90), (45, true, 6), (47, true, 6), (53, true, 90), (55, true, 6), (57, true, 14), (58, true, 20), (59, true, 14), (60, true, 14), (61, true, 20), (63, true, 14), (66, true, 6), (67, true, 8), (68, true, 20), (69, true, 20), (70, true, 14), (71, true, 14), (74, true, 20), (75, true, 20), (76, true, 20), (77, true, 10), (78, true, 20), (79, true, 20), (83, true, 90), (87, true, 90), (88, true, 20), (89, true, 20), (91, true, 50), (98, true, 90), (100, true, 6), (101, true, 39), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 20), (106, true, 20), (107, true, 20), (114, false, 540)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse0)
    (cert := [(0, true, 30), (2, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 50), (10, true, 30), (12, true, 30), (16, true, 17), (19, true, 17), (20, true, 30), (21, true, 30), (22, true, 20), (31, true, 460), (32, true, 430), (35, true, 17), (37, true, 13), (39, true, 4), (40, true, 80), (45, true, 17), (47, true, 17), (51, true, 80), (55, true, 17), (57, true, 13), (58, true, 30), (59, true, 13), (60, true, 13), (63, true, 13), (64, true, 15), (66, true, 17), (69, true, 30), (70, true, 13), (71, true, 9), (72, true, 30), (74, true, 15), (76, true, 80), (81, true, 80), (85, true, 80), (88, true, 30), (89, true, 30), (90, true, 20), (92, true, 10), (93, true, 30), (94, true, 30), (96, true, 10), (100, true, 17), (101, true, 23), (102, true, 30), (103, true, 460), (104, true, 30), (105, true, 30), (106, true, 30), (107, true, 30), (113, false, 430), (114, true, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse0)
    (cert := [(1, true, 22), (3, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 2), (10, true, 13), (14, true, 16), (16, true, 20), (17, true, 6), (18, true, 12), (19, true, 14), (23, true, 24), (24, true, 2), (33, true, 24), (34, true, 24), (35, true, 16), (36, true, 10), (38, true, 24), (39, true, 2), (41, true, 20), (42, true, 6), (44, true, 12), (46, true, 14), (48, true, 10), (49, true, 16), (50, true, 24), (52, true, 2), (54, true, 2), (56, true, 24), (57, true, 4), (60, true, 24), (62, true, 24), (65, true, 24), (66, true, 2), (67, true, 24), (71, true, 4), (73, true, 24), (78, true, 24), (79, true, 2), (80, true, 22), (82, true, 4), (84, true, 2), (86, true, 24), (88, true, 2), (89, true, 24), (95, true, 11), (96, true, 4), (97, true, 11), (99, true, 13), (102, true, 2), (103, true, 24), (104, true, 24), (105, true, 24), (106, true, 24), (107, true, 24), (113, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse0)
    (cert := [(26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (109, false, 1), (112, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

