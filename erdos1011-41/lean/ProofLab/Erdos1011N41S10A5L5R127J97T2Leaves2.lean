import ProofLab.Erdos1011N41S10A5L5R127J97T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J97t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 2 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J97t2_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 108), (3, true, 114), (4, true, 114), (5, true, 108), (6, true, 114), (7, true, 114), (8, true, 114), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 95), (14, true, 54), (15, true, 114), (16, true, 114), (17, true, 114), (18, true, 114), (19, true, 114), (20, true, 114), (21, true, 60), (22, true, 60), (23, true, 60), (24, true, 60), (25, true, 19), (26, true, 76), (27, true, 42), (28, true, 18), (29, true, 42), (30, true, 18), (31, true, 60), (32, true, 54), (33, true, 6), (34, true, 76), (35, true, 19), (36, true, 114), (37, true, 54), (38, true, 6), (39, true, 54), (40, true, 66), (41, true, 54), (42, true, 54), (43, true, 54), (44, true, 54), (45, true, 12), (46, true, 6), (47, true, 102), (48, true, 72), (49, true, 6), (50, true, 6), (51, true, 38), (52, true, 38), (53, true, 19), (54, true, 95), (55, true, 95), (56, true, 3), (57, true, 35), (58, true, 19), (59, true, 114), (60, true, 114), (61, true, 114), (62, true, 114), (63, true, 738)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J97t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
