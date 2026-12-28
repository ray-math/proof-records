import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 5), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 5), (15, true, 2), (16, true, 2), (17, true, 8), (18, true, 2), (35, true, 2), (36, true, 2), (37, true, 6), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (47, true, 3), (49, true, 2), (52, true, 2), (53, true, 3), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 3), (65, true, 3), (76, true, 2), (81, true, 1), (84, true, 5), (87, true, 2), (88, true, 2), (90, false, 3), (91, true, 2), (92, true, 6), (93, true, 1), (94, true, 2), (95, false, 3), (96, false, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse2)
    (cert := [(0, true, 62), (1, true, 62), (5, true, 82), (6, true, 62), (7, true, 62), (8, true, 82), (11, true, 82), (13, true, 82), (15, true, 20), (16, true, 82), (17, true, 240), (18, true, 90), (19, true, 8), (20, true, 12), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 10), (28, true, 10), (29, true, 20), (30, true, 2), (31, true, 18), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 62), (36, true, 62), (38, true, 62), (39, true, 20), (41, true, 62), (42, true, 20), (43, true, 62), (44, true, 20), (45, true, 20), (46, true, 42), (48, true, 20), (49, true, 62), (50, true, 2), (51, true, 18), (52, true, 62), (53, true, 144), (54, true, 62), (56, true, 62), (58, true, 62), (60, true, 20), (61, true, 158), (62, true, 20), (63, true, 20), (64, true, 20), (66, true, 82), (67, true, 82), (68, true, 82), (69, true, 20), (70, true, 8), (71, true, 20), (72, true, 20), (73, true, 16), (74, true, 4), (75, true, 20), (77, true, 62), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 31), (82, true, 62), (83, true, 62), (84, true, 82), (85, true, 82), (86, true, 82), (87, true, 82), (88, true, 62), (89, true, 20), (90, false, 158), (91, true, 62), (93, true, 82), (94, true, 20), (96, true, 246), (97, false, 8), (98, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
