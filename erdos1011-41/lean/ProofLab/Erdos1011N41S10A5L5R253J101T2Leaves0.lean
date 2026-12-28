import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse0)
    (cert := [(2, true, 2), (3, true, 28), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 2), (15, true, 6), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 2), (21, true, 50), (24, true, 4), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 6), (31, true, 4), (32, true, 2), (33, true, 36), (34, true, 6), (35, true, 12), (37, true, 6), (39, true, 2), (40, true, 10), (41, true, 6), (43, true, 6), (46, true, 6), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 6), (58, true, 12), (59, true, 6), (60, true, 2), (61, true, 4), (62, true, 3), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, false, 36), (69, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (6, true, 38), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 5), (13, true, 5), (14, true, 3), (15, true, 8), (16, true, 2), (17, true, 3), (18, true, 3), (19, true, 5), (20, true, 3), (22, true, 3), (23, true, 67), (24, true, 5), (25, true, 3), (26, true, 3), (27, true, 2), (28, true, 3), (30, true, 8), (31, true, 5), (32, true, 3), (33, true, 47), (34, true, 8), (35, true, 3), (36, true, 13), (37, true, 8), (38, true, 13), (39, true, 3), (42, true, 8), (44, true, 8), (45, true, 1), (47, true, 3), (48, true, 1), (49, true, 3), (50, true, 3), (51, true, 3), (53, true, 2), (54, true, 8), (57, true, 8), (58, true, 16), (59, true, 8), (60, true, 3), (61, true, 5), (62, true, 4), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, false, 47), (69, true, 3), (70, false, 67)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
