import ProofLab.Erdos1011SparseS10A7L5EdgeB1R127J101T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t4_sparse1)
    (cert := [(0, true, 35), (1, true, 35), (2, true, 32), (3, true, 32), (4, true, 32), (5, true, 3), (6, true, 35), (7, true, 35), (8, true, 35), (9, true, 35), (10, true, 35), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 16), (28, true, 16), (29, true, 3), (30, true, 16), (31, true, 3), (32, true, 3), (33, true, 16), (34, true, 3), (35, true, 3), (36, true, 2), (37, true, 1), (38, true, 35), (39, true, 32), (40, true, 9), (41, true, 3), (42, true, 3), (43, true, 16), (44, true, 16), (45, true, 3), (46, true, 16), (47, true, 3), (48, true, 3), (49, true, 16), (50, true, 1), (51, true, 2), (52, true, 16), (53, true, 16), (54, true, 3), (55, true, 16), (56, true, 3), (57, true, 3), (58, true, 16), (59, true, 3), (60, true, 32), (61, true, 16), (62, true, 16), (63, true, 32), (64, true, 3), (65, true, 35), (66, true, 3), (67, true, 10), (68, true, 16), (69, true, 3), (70, true, 16), (71, true, 3), (72, true, 16), (73, true, 16), (74, true, 16), (75, true, 32), (76, true, 3), (77, true, 16), (78, true, 32), (79, true, 32), (80, true, 32), (81, true, 32), (82, true, 3), (83, true, 35), (84, true, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

