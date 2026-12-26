import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse11

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse11)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 1092), (3, true, 1092), (4, true, 1008), (5, true, 1008), (6, true, 1092), (7, true, 1092), (8, true, 1092), (9, true, 416), (10, true, 416), (11, true, 588), (12, true, 588), (13, true, 588), (14, true, 416), (15, true, 416), (16, true, 416), (17, true, 416), (18, true, 504), (19, true, 1092), (20, true, 1092), (21, true, 1092), (22, true, 1092), (23, true, 1092), (24, true, 1092), (25, true, 416), (26, true, 588), (27, true, 588), (28, true, 588), (29, true, 416), (30, true, 104), (31, true, 104), (32, true, 208), (33, true, 260), (34, true, 156), (35, true, 416), (36, true, 336), (37, true, 252), (38, true, 588), (39, true, 504), (40, true, 84), (41, true, 416), (42, true, 260), (43, true, 156), (44, true, 104), (45, true, 312), (46, true, 416), (47, true, 1092), (48, true, 504), (49, true, 84), (50, true, 156), (51, true, 260), (52, true, 504), (53, true, 504), (54, true, 504), (55, true, 168), (56, true, 84), (57, true, 924), (58, true, 756), (59, true, 84), (60, true, 156), (61, true, 260), (62, true, 416), (63, true, 416), (64, true, 416), (65, true, 416), (66, true, 42), (67, true, 187), (68, true, 317), (69, true, 1092), (70, true, 1092), (71, true, 1092), (72, true, 1092), (73, true, 7056)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

