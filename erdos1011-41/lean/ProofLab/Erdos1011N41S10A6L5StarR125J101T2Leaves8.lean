import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse8)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 4), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 2), (16, true, 8), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 10), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 6), (38, true, 4), (39, true, 3), (40, true, 4), (41, true, 14), (42, true, 14), (43, true, 10), (44, true, 14), (45, true, 14), (47, true, 14), (48, true, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
