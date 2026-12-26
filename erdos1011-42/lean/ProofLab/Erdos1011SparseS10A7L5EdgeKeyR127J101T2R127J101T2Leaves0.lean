import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(1, true, 8), (2, true, 8), (4, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 12), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 8), (16, true, 8), (17, true, 140), (19, true, 2), (20, true, 6), (21, true, 3), (23, true, 3), (25, true, 3), (26, true, 8), (27, true, 8), (28, true, 4), (30, true, 8), (31, true, 132), (37, true, 3), (40, true, 3), (41, true, 3), (42, true, 20), (45, true, 3), (47, true, 3), (49, true, 3), (51, true, 20), (54, true, 5), (55, true, 5), (56, true, 8), (57, true, 5), (59, true, 8), (60, true, 2), (61, true, 8), (62, true, 3), (63, true, 2), (64, true, 5), (65, true, 2), (66, true, 16), (67, true, 20), (70, true, 20), (75, true, 20), (76, true, 4), (77, true, 8), (78, true, 8), (79, true, 40), (82, true, 3), (83, true, 7), (84, true, 8), (85, true, 132), (86, true, 8), (87, true, 8), (88, true, 8), (92, false, 8), (94, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 28), (18, true, 2), (22, true, 1), (23, true, 1), (24, true, 1), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 26), (36, true, 1), (39, true, 1), (41, true, 1), (44, true, 4), (45, true, 1), (48, true, 1), (49, true, 1), (53, true, 4), (54, true, 1), (56, true, 2), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 2), (63, true, 1), (65, true, 1), (66, true, 4), (69, true, 4), (72, true, 4), (73, true, 2), (74, true, 2), (78, true, 4), (81, true, 8), (82, true, 1), (83, true, 1), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 26), (92, false, 2), (94, true, 2), (97, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 24), (22, true, 2), (23, true, 2), (24, true, 1), (25, true, 1), (28, true, 4), (30, true, 3), (32, true, 3), (35, true, 27), (36, true, 2), (38, true, 24), (39, true, 2), (41, true, 2), (43, true, 4), (45, true, 1), (46, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (54, true, 1), (56, true, 2), (58, true, 3), (59, true, 1), (60, true, 1), (61, true, 3), (63, true, 1), (66, true, 6), (68, true, 4), (71, true, 4), (73, true, 3), (74, true, 1), (76, true, 3), (77, true, 1), (80, true, 8), (82, true, 2), (84, true, 3), (85, true, 3), (86, true, 3), (90, false, 24), (92, false, 3), (94, true, 3), (97, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 24), (18, true, 3), (22, true, 2), (23, true, 2), (24, true, 1), (25, true, 1), (26, true, 2), (28, true, 2), (30, true, 3), (32, true, 3), (33, true, 3), (34, true, 21), (36, true, 2), (39, true, 2), (41, true, 2), (44, true, 4), (45, true, 1), (46, true, 1), (48, true, 2), (49, true, 2), (53, true, 4), (54, true, 1), (56, true, 2), (58, true, 3), (59, true, 1), (60, true, 1), (61, true, 3), (63, true, 1), (66, true, 6), (69, true, 4), (72, true, 4), (73, true, 1), (74, true, 3), (77, true, 3), (78, true, 1), (80, true, 1), (81, true, 7), (82, true, 2), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 24), (92, false, 3), (94, true, 3), (96, true, 3), (97, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

