import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse17)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 5), (5, true, 10), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 10), (20, true, 10), (21, true, 5), (22, true, 50), (24, true, 6), (25, true, 6), (26, true, 3), (28, true, 5), (29, true, 6), (30, true, 3), (31, true, 6), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (39, true, 10), (41, true, 5), (42, true, 10), (45, true, 10), (46, true, 5), (47, true, 5), (49, true, 10), (50, true, 10), (52, true, 20), (54, true, 5), (55, true, 5), (57, true, 5), (58, true, 5), (59, true, 10), (60, true, 5), (61, true, 10), (62, true, 10), (64, true, 5), (65, true, 5), (67, true, 10), (68, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse17)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 5), (5, true, 10), (6, true, 5), (7, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (19, true, 10), (21, true, 5), (23, true, 10), (24, true, 6), (25, true, 6), (26, true, 3), (27, true, 50), (28, true, 5), (29, true, 6), (30, true, 3), (31, true, 6), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 10), (40, true, 10), (41, true, 5), (43, true, 10), (44, true, 10), (48, true, 10), (49, true, 10), (51, true, 10), (53, true, 20), (54, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 5), (68, true, 10), (69, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse17_subset r hr


end ProofLab.Erdos1011N41
