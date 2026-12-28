import ProofLab.Erdos1011N41S8L5R127J101T6Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t6_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 6 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t6_sparse2)
    (cert := [(0, true, 250), (1, true, 56), (2, true, 250), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 74), (8, true, 28), (9, true, 250), (10, true, 250), (11, true, 28), (12, true, 250), (13, true, 222), (14, true, 222), (15, true, 28), (16, true, 222), (17, true, 222), (18, true, 222), (19, true, 28), (20, true, 56), (21, true, 74), (22, true, 56), (23, true, 2), (24, true, 54), (25, true, 56), (26, true, 56), (27, true, 56), (28, true, 74), (29, true, 56), (30, true, 56), (31, true, 56), (32, true, 56), (33, true, 74), (34, true, 26), (35, true, 30), (36, true, 74), (37, true, 74), (38, true, 222), (39, true, 56), (40, true, 52), (41, true, 78), (42, true, 24), (43, true, 32), (44, true, 56), (45, true, 74), (46, true, 74), (47, true, 37), (48, true, 176), (49, true, 250), (50, true, 278), (51, true, 278), (52, true, 278), (53, true, 222), (54, true, 28), (55, true, 28), (56, true, 500), (57, true, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
