import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse13)
    (cert := [(8, true, 40), (9, true, 10), (10, true, 40), (12, true, 30), (15, true, 40), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (25, true, 10), (27, true, 14), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 10), (36, true, 10), (38, true, 10), (42, true, 10), (44, true, 40), (46, true, 40), (52, true, 10), (58, true, 5), (62, true, 40), (63, false, 40), (64, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse13)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (9, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (16, true, 5), (17, true, 60), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 8), (24, true, 2), (25, true, 9), (26, true, 1), (27, true, 8), (28, true, 1), (29, true, 13), (31, true, 4), (34, true, 10), (35, true, 10), (37, true, 10), (39, true, 5), (40, true, 7), (41, true, 8), (43, true, 10), (44, true, 5), (45, true, 10), (47, true, 10), (48, true, 10), (49, true, 5), (50, true, 5), (51, true, 20), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (64, true, 5), (65, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse13_subset r hr


end ProofLab.Erdos1011N41
