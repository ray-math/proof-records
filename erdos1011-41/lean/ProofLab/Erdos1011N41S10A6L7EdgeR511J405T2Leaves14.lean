import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse14)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (19, true, 10), (20, true, 10), (21, true, 50), (22, true, 10), (23, true, 6), (25, true, 4), (27, true, 10), (28, true, 9), (29, true, 1), (30, true, 10), (31, true, 1), (32, true, 8), (33, true, 2), (34, true, 1), (36, true, 10), (37, true, 7), (38, true, 3), (39, true, 10), (41, true, 3), (42, true, 6), (43, true, 4), (44, true, 3), (45, true, 10), (47, true, 10), (48, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (54, true, 20), (56, true, 10), (57, true, 10), (58, true, 5), (60, true, 10), (62, true, 10), (63, true, 10), (66, true, 10), (67, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse14)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (22, true, 10), (23, true, 6), (24, true, 4), (26, true, 50), (27, true, 10), (28, true, 10), (30, true, 10), (31, true, 1), (32, true, 8), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 10), (37, true, 7), (38, true, 3), (39, true, 6), (40, true, 4), (41, true, 3), (42, true, 6), (44, true, 7), (46, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 10), (55, true, 20), (56, true, 10), (57, true, 10), (58, true, 5), (59, true, 10), (61, true, 10), (62, true, 10), (65, true, 10), (66, true, 10), (68, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse14_subset r hr


end ProofLab.Erdos1011N41
