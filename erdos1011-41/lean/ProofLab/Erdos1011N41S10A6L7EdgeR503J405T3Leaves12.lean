import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse12)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 5), (6, true, 10), (7, true, 10), (11, true, 5), (13, true, 10), (15, true, 10), (16, true, 5), (17, true, 10), (18, true, 5), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 10), (29, true, 5), (31, true, 6), (32, true, 6), (33, true, 3), (34, true, 50), (35, true, 5), (36, true, 6), (37, true, 3), (38, true, 6), (39, true, 1), (40, true, 11), (42, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 10), (48, true, 10), (49, true, 5), (50, true, 10), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 20), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (62, true, 10), (63, true, 10), (66, true, 5), (67, true, 5), (69, true, 10), (72, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse12)
    (cert := [(2, true, 2), (3, true, 2), (5, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 1), (24, true, 1), (25, true, 1), (28, true, 2), (29, true, 1), (30, true, 2), (32, true, 3), (35, true, 1), (37, true, 2), (38, true, 1), (41, true, 2), (42, true, 6), (43, true, 4), (44, true, 1), (46, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (56, true, 2), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, false, 2), (69, true, 2), (70, true, 2), (71, true, 5), (73, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse12_subset r hr


end ProofLab.Erdos1011N41
