import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse112

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf224 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse112)
    (cert := [(0, true, 30), (1, true, 33), (2, true, 33), (3, true, 30), (4, true, 30), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 15), (17, true, 15), (18, true, 15), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 10), (23, true, 3), (24, true, 3), (25, true, 30), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 15), (30, true, 15), (31, true, 15), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 10), (36, true, 3), (37, true, 15), (38, true, 15), (39, true, 15), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 10), (44, true, 3), (45, true, 30), (46, true, 15), (47, true, 15), (48, true, 30), (49, true, 15), (50, true, 15), (51, true, 15), (52, true, 3), (53, true, 10), (54, true, 3), (55, true, 10), (56, true, 3), (57, true, 33), (58, true, 33), (59, true, 33), (60, true, 33), (61, true, 33), (62, true, 33), (63, true, 33), (64, true, 33), (65, true, 33), (66, true, 33), (67, true, 33), (68, true, 33), (69, true, 10), (70, true, 10), (71, true, 5), (72, true, 33), (73, true, 33), (74, true, 30), (75, true, 30), (76, true, 33), (77, true, 30), (78, true, 3), (79, true, 386), (80, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse112_subset r hr


end ProofLab.Erdos1011N41
