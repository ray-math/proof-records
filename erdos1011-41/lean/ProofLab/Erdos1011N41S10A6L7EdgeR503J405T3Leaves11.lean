import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse11)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 5), (5, true, 10), (7, true, 5), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (21, true, 5), (23, true, 10), (24, true, 10), (25, true, 5), (26, true, 50), (28, true, 6), (29, true, 6), (30, true, 3), (31, true, 5), (33, true, 6), (34, true, 3), (35, true, 6), (36, true, 1), (37, true, 11), (40, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 10), (47, true, 10), (48, true, 5), (49, true, 10), (50, true, 10), (51, true, 5), (52, true, 5), (53, true, 10), (54, true, 10), (55, true, 20), (57, true, 5), (58, true, 5), (59, true, 5), (61, true, 5), (63, true, 10), (65, true, 5), (66, true, 10), (67, true, 10), (69, true, 5), (70, true, 5), (72, true, 10), (73, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse11)
    (cert := [(0, true, 10), (1, true, 30), (2, true, 30), (3, true, 30), (5, true, 30), (6, true, 20), (7, true, 20), (8, true, 30), (9, true, 30), (11, true, 10), (12, true, 30), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (18, true, 20), (19, true, 20), (20, true, 10), (21, true, 20), (22, true, 10), (24, true, 30), (25, true, 20), (27, true, 30), (28, true, 22), (29, true, 12), (30, true, 16), (31, true, 20), (32, true, 10), (33, true, 22), (34, true, 6), (35, true, 22), (36, true, 12), (37, true, 32), (38, true, 20), (39, true, 70), (41, true, 10), (44, true, 50), (46, true, 40), (48, true, 30), (56, true, 30), (60, true, 5), (62, true, 10), (64, true, 20), (65, true, 10), (67, true, 30), (68, true, 30), (69, true, 30), (70, true, 30), (72, true, 30), (73, true, 30), (74, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse11_subset r hr


end ProofLab.Erdos1011N41
