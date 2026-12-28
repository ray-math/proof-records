import ProofLab.Erdos1011N41S8L5R111J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t4_sparse1)
    (cert := [(0, true, 124), (1, true, 94), (2, true, 86), (3, true, 94), (4, true, 30), (5, true, 30), (6, true, 94), (7, true, 8), (8, true, 30), (9, true, 8), (10, true, 94), (11, true, 94), (12, true, 94), (13, true, 30), (14, true, 94), (15, true, 30), (16, true, 30), (17, true, 124), (18, true, 8), (19, true, 8), (20, true, 22), (21, true, 30), (22, true, 30), (23, true, 8), (24, true, 8), (25, true, 30), (26, true, 30), (27, true, 30), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 70), (32, true, 32), (33, true, 30), (34, true, 34), (35, true, 4), (36, true, 26), (37, true, 4), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 94), (42, true, 4), (43, true, 43), (44, true, 124), (45, true, 124), (46, true, 116), (47, true, 124), (48, true, 124), (49, true, 94), (50, true, 30), (51, true, 94), (52, true, 94)])
    (bcert := [(246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
