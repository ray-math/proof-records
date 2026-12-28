import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse22)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 50), (25, true, 10), (26, true, 8), (27, true, 2), (30, true, 10), (31, true, 4), (32, true, 2), (33, true, 4), (34, true, 10), (35, true, 4), (37, true, 10), (38, true, 4), (39, true, 10), (40, true, 10), (42, true, 10), (44, true, 6), (48, true, 4), (49, true, 10), (51, true, 10), (52, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (59, true, 20), (61, true, 10), (62, true, 10), (63, true, 5), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (70, true, 10), (71, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse22)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (26, true, 6), (28, true, 4), (29, true, 50), (30, true, 10), (31, true, 9), (33, true, 1), (34, true, 10), (35, true, 1), (36, true, 8), (37, true, 2), (38, true, 1), (39, true, 10), (40, true, 7), (41, true, 3), (42, true, 10), (43, true, 3), (45, true, 6), (46, true, 4), (47, true, 3), (50, true, 10), (51, true, 10), (53, true, 10), (54, true, 10), (56, true, 10), (58, true, 10), (60, true, 20), (61, true, 10), (62, true, 10), (63, true, 5), (64, true, 10), (67, true, 10), (68, true, 10), (71, true, 10), (72, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse22_subset r hr


end ProofLab.Erdos1011N41
