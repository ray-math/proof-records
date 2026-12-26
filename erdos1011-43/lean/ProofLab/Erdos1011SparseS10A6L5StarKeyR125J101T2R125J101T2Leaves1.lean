import ProofLab.Erdos1011SparseS10A6L5StarKeyR125J101T2R125J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (9, true, 10), (10, true, 10), (12, true, 9), (13, true, 5), (14, true, 1), (15, true, 3), (17, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (35, true, 9), (37, true, 9), (39, true, 10), (42, true, 9), (45, true, 9), (47, true, 10), (48, true, 7), (49, true, 1), (50, true, 1), (51, true, 5), (52, true, 10), (53, true, 3), (54, true, 1), (58, true, 9), (60, true, 10), (63, true, 1), (64, true, 1), (65, true, 7), (66, true, 10), (68, true, 10), (70, true, 10), (73, true, 10), (76, true, 10), (78, true, 4), (79, true, 1), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (90, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse1)
    (cert := [(21, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (88, false, 1), (89, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse1)
    (cert := [(0, true, 3), (1, true, 3), (4, true, 40), (5, true, 3), (6, true, 3), (7, true, 5), (8, true, 3), (9, true, 3), (11, true, 1), (12, true, 1), (15, true, 2), (16, true, 1), (18, true, 3), (19, true, 3), (20, true, 1), (22, true, 37), (23, true, 40), (24, true, 40), (25, true, 37), (33, true, 2), (36, true, 2), (38, true, 8), (41, true, 2), (43, true, 1), (44, true, 1), (47, true, 8), (48, true, 1), (50, true, 1), (51, true, 1), (53, true, 2), (55, true, 3), (56, true, 1), (57, true, 3), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 3), (63, true, 3), (67, true, 8), (69, true, 8), (70, true, 2), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 2), (77, true, 8), (79, true, 2), (80, true, 2), (81, true, 3), (82, true, 3), (83, true, 40), (84, true, 3), (85, true, 3), (86, true, 3), (88, true, 117), (89, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R125J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 125 101 2 ++ [⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R125J101t2_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 1), (9, true, 2), (11, true, 2), (15, true, 2), (20, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (34, true, 2), (36, true, 2), (39, true, 1), (40, true, 1), (41, true, 2), (44, true, 2), (46, true, 2), (49, true, 2), (51, true, 2), (55, true, 2), (59, true, 2), (62, true, 2), (63, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (74, true, 2), (76, true, 2), (78, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (89, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

