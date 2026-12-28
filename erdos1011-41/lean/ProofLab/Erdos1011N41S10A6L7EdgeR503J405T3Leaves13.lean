import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13)
    (cert := [(0, true, 4), (1, true, 2), (3, true, 2), (4, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (13, true, 4), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 46), (25, true, 25), (26, true, 25), (27, true, 17), (28, true, 17), (29, true, 25), (31, true, 25), (33, true, 321), (36, true, 75), (37, true, 25), (38, true, 17), (39, true, 17), (40, true, 75), (42, true, 4), (43, true, 54), (44, true, 25), (45, true, 2), (47, true, 21), (48, true, 96), (50, true, 50), (51, true, 2), (53, true, 4), (54, true, 4), (55, true, 2), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 25), (72, true, 4), (73, true, 2), (79, true, 2), (80, false, 321)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13)
    (cert := [(2, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 2), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 1), (26, true, 1), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 1), (40, true, 2), (41, true, 1), (43, true, 2), (44, true, 1), (45, true, 2), (46, true, 8), (47, true, 5), (49, true, 2), (51, true, 2), (52, true, 2), (63, true, 2), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (74, false, 2), (75, true, 2), (76, true, 2), (79, true, 10), (80, true, 1), (81, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_subset r hr


end ProofLab.Erdos1011N41
