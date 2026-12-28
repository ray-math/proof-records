import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse39)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 1), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 3), (11, true, 3), (12, true, 5), (13, true, 3), (14, true, 6), (15, true, 6), (16, true, 3), (17, true, 6), (18, true, 3), (19, true, 6), (20, true, 5), (21, true, 3), (22, true, 6), (23, true, 3), (24, true, 3), (25, true, 6), (26, true, 3), (27, true, 6), (28, true, 3), (29, true, 5), (30, true, 4), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 1), (35, true, 5), (36, true, 1), (37, true, 4), (38, true, 3), (39, true, 3), (40, true, 6), (41, true, 2), (42, true, 1), (43, true, 6), (44, true, 6), (45, true, 5), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (52, true, 6), (53, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse39_subset r hr


end ProofLab.Erdos1011N41
