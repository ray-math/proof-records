import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse15)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 6), (22, true, 6), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 6), (27, true, 6), (30, true, 6), (33, true, 6), (34, true, 6), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 16), (42, true, 6), (46, true, 6), (48, true, 6), (53, true, 2), (57, true, 2), (60, true, 2), (64, true, 3), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (71, true, 4), (76, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse15)
    (cert := [(2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 26), (20, true, 138), (22, true, 28), (24, true, 28), (26, true, 28), (28, true, 28), (29, true, 39), (30, true, 41), (31, true, 13), (32, true, 13), (36, true, 28), (40, true, 28), (41, true, 28), (43, true, 26), (44, true, 28), (45, true, 26), (47, true, 28), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 14), (69, true, 2), (77, false, 166)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse15_subset r hr


end ProofLab.Erdos1011N41
