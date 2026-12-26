import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J101T2R255J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J101t2_sparse0)
    (cert := [(1, true, 10), (2, true, 20), (3, true, 20), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 20), (9, true, 10), (12, true, 10), (14, true, 10), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 30), (22, true, 20), (24, true, 20), (26, true, 20), (27, true, 10), (29, true, 20), (30, true, 280), (36, true, 50), (40, true, 24), (41, true, 24), (42, true, 2), (43, true, 20), (44, true, 20), (45, true, 10), (46, true, 24), (47, true, 24), (48, true, 2), (49, true, 4), (50, true, 4), (52, true, 50), (57, true, 50), (62, true, 50), (65, true, 10), (66, true, 20), (67, true, 20), (71, true, 100), (76, true, 20), (77, true, 20), (78, true, 10), (79, true, 25), (84, true, 20), (85, true, 20), (86, true, 20), (88, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 8), (4, true, 8), (5, true, 4), (7, true, 4), (8, true, 8), (9, true, 4), (10, true, 8), (15, true, 4), (16, true, 4), (17, true, 8), (18, true, 8), (19, true, 4), (20, true, 10), (22, true, 8), (24, true, 8), (25, true, 4), (26, true, 6), (28, true, 8), (29, true, 4), (31, true, 8), (32, true, 112), (38, true, 18), (40, true, 8), (41, true, 8), (42, true, 2), (43, true, 8), (44, true, 8), (45, true, 2), (46, true, 8), (47, true, 8), (48, true, 2), (55, true, 18), (56, true, 2), (58, true, 8), (59, true, 8), (63, true, 18), (68, true, 18), (74, true, 36), (76, true, 8), (77, true, 8), (78, true, 2), (79, true, 9), (82, true, 8), (85, true, 8), (86, true, 8), (88, true, 8), (89, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J101t2_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (7, true, 8), (8, true, 4), (9, true, 4), (11, true, 8), (13, true, 4), (15, true, 4), (16, true, 4), (17, true, 8), (18, true, 8), (19, true, 4), (20, true, 10), (22, true, 8), (23, true, 4), (24, true, 4), (26, true, 6), (28, true, 4), (29, true, 8), (31, true, 8), (33, true, 4), (34, true, 108), (39, true, 18), (40, true, 8), (41, true, 8), (42, true, 2), (43, true, 8), (44, true, 8), (45, true, 2), (46, true, 8), (47, true, 8), (48, true, 2), (51, true, 2), (53, true, 8), (54, true, 8), (60, true, 18), (64, true, 18), (69, true, 18), (75, true, 36), (76, true, 8), (77, true, 8), (78, true, 2), (79, true, 9), (83, true, 8), (84, true, 8), (86, true, 8), (88, true, 8), (89, true, 4), (90, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 101 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J101t2_sparse0)
    (cert := [(0, true, 56), (2, true, 56), (4, true, 56), (7, true, 56), (8, true, 28), (9, true, 28), (11, true, 56), (13, true, 28), (15, true, 28), (16, true, 28), (17, true, 56), (18, true, 56), (19, true, 28), (20, true, 70), (21, true, 56), (23, true, 56), (26, true, 6), (31, true, 56), (33, true, 56), (35, true, 56), (37, true, 6), (40, true, 56), (41, true, 56), (42, true, 14), (43, true, 56), (44, true, 56), (45, true, 14), (46, true, 56), (47, true, 56), (48, true, 14), (51, true, 6), (59, true, 6), (61, true, 6), (66, true, 6), (70, true, 38), (72, true, 56), (73, true, 38), (76, true, 56), (77, true, 56), (78, true, 14), (80, true, 6), (81, true, 57), (83, true, 56), (84, true, 56), (86, true, 56), (88, true, 56), (89, true, 56), (90, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

