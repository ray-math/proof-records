import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse7)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 4), (8, true, 12), (9, true, 16), (10, true, 21), (11, true, 21), (12, true, 21), (13, true, 16), (14, true, 6), (15, true, 10), (16, true, 6), (17, true, 10), (18, true, 16), (19, true, 21), (20, true, 21), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 4), (29, true, 12), (30, true, 21), (31, true, 21), (32, true, 21), (33, true, 16), (34, true, 16), (35, true, 6), (36, true, 10), (37, true, 16), (38, true, 21), (39, true, 21), (40, true, 21), (41, true, 16), (42, true, 16), (43, true, 16), (44, true, 16), (45, true, 21), (46, true, 42), (47, true, 16), (48, true, 42), (49, true, 21), (50, true, 42), (51, true, 21), (52, true, 16), (53, true, 2), (54, true, 14), (55, true, 16), (56, true, 6), (57, true, 10), (58, true, 16), (59, true, 8), (60, true, 13), (61, true, 42), (62, true, 42), (63, true, 42), (64, true, 42), (65, true, 126), (66, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
