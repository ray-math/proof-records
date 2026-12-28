import ProofLab.Erdos1011N41S8L5R237J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J37t3_sparse0)
    (cert := [(0, true, 2960), (1, true, 16), (2, true, 16), (3, true, 308), (4, true, 754), (5, true, 2088), (6, true, 2072), (7, true, 2072), (8, true, 1342), (9, true, 1334), (10, true, 2080), (11, true, 16), (12, true, 888), (13, true, 2072), (14, true, 8), (15, true, 2080), (16, true, 1334), (17, true, 16), (18, true, 888), (19, true, 1334), (20, true, 1480), (21, true, 1642), (22, true, 1626), (23, true, 16), (24, true, 16), (25, true, 888), (26, true, 92), (27, true, 812), (28, true, 592), (29, true, 296), (30, true, 1334), (31, true, 16), (32, true, 888), (33, true, 1334), (34, true, 1480), (35, true, 1642), (36, true, 1626), (37, true, 16), (38, true, 16), (39, true, 888), (40, true, 156), (41, true, 748), (42, true, 592), (43, true, 296), (44, true, 16), (45, true, 888), (46, true, 2668), (47, true, 16), (48, true, 16), (49, true, 888), (50, true, 904), (51, true, 888), (52, true, 1334), (53, true, 373), (54, true, 880), (55, true, 2976), (56, true, 2072), (57, true, 888), (58, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
