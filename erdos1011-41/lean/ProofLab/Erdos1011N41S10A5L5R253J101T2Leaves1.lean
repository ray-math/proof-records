import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 6), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 8), (30, true, 8), (31, true, 25), (32, true, 25), (35, true, 8), (36, true, 8), (37, true, 40), (38, true, 8), (39, true, 14), (40, true, 2), (42, true, 2), (43, true, 6), (45, true, 16), (46, true, 8), (48, true, 8), (49, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 16), (55, true, 8), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 4), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 2), (66, false, 40), (67, true, 2), (68, true, 2), (69, false, 25), (70, false, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (16, true, 6), (19, true, 6), (22, true, 6), (24, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 2), (30, true, 4), (31, true, 30), (33, true, 6), (34, true, 6), (36, true, 6), (37, true, 20), (38, true, 6), (39, true, 4), (40, true, 6), (41, true, 2), (42, true, 6), (44, true, 4), (45, true, 8), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (52, true, 6), (53, true, 6), (54, true, 12), (55, true, 6), (57, true, 6), (59, true, 3), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, false, 20), (67, true, 6), (68, true, 6), (69, false, 30), (70, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
