import ProofLab.Erdos1011SparseS8L5KeyR127J101T5R127J101T5Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t5_sparse1)
    (cert := [(0, true, 250), (1, true, 56), (2, true, 250), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 74), (8, true, 28), (9, true, 250), (10, true, 250), (11, true, 28), (12, true, 250), (13, true, 222), (14, true, 222), (15, true, 28), (16, true, 222), (17, true, 222), (18, true, 222), (19, true, 28), (20, true, 56), (21, true, 74), (22, true, 56), (23, true, 2), (24, true, 54), (25, true, 56), (26, true, 56), (27, true, 56), (28, true, 74), (29, true, 56), (30, true, 56), (31, true, 24), (32, true, 32), (33, true, 56), (34, true, 74), (35, true, 26), (36, true, 30), (37, true, 74), (38, true, 74), (39, true, 222), (40, true, 56), (41, true, 52), (42, true, 78), (43, true, 56), (44, true, 56), (45, true, 74), (46, true, 74), (47, true, 37), (48, true, 176), (49, true, 250), (50, true, 278), (51, true, 278), (52, true, 278), (53, true, 222), (54, true, 28), (55, true, 28), (56, true, 500), (57, true, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

