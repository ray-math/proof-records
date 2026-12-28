import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8)
    (cert := [(0, true, 40), (3, true, 110), (5, true, 150), (6, true, 150), (7, true, 150), (8, true, 10), (9, true, 10), (10, true, 150), (11, true, 60), (12, true, 130), (13, true, 160), (14, true, 150), (15, true, 150), (17, true, 160), (18, true, 160), (19, true, 160), (20, true, 150), (21, true, 10), (22, true, 150), (24, true, 150), (25, true, 150), (27, true, 150), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 150), (45, true, 150), (46, true, 160), (47, true, 10), (48, true, 94), (49, true, 84), (50, true, 122), (51, true, 10), (52, true, 150), (53, true, 10), (54, true, 94), (56, true, 56), (57, true, 10), (59, true, 94), (60, true, 178), (61, true, 28), (62, true, 10), (63, true, 84), (65, true, 384), (66, true, 610), (67, true, 150), (69, true, 450), (75, true, 300), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (87, true, 150), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 75), (92, true, 150), (93, true, 150), (94, true, 150), (96, true, 10), (97, true, 100), (98, true, 30), (99, true, 150), (100, true, 10), (102, true, 150), (103, true, 160), (104, true, 10), (106, true, 10), (107, true, 20), (108, true, 460), (109, false, 750)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 6), (22, true, 6), (23, true, 2), (24, true, 4), (25, true, 6), (26, true, 6), (44, true, 46), (49, true, 12), (52, true, 6), (55, true, 6), (58, true, 2), (60, true, 14), (63, true, 2), (64, true, 14), (66, true, 6), (68, true, 6), (69, true, 8), (70, true, 8), (71, true, 4), (72, true, 8), (73, true, 4), (74, true, 16), (85, true, 2), (86, true, 2), (87, true, 2), (91, true, 3), (95, true, 2), (96, true, 2), (99, true, 2), (110, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse8_subset r hr


end ProofLab.Erdos1011N41
