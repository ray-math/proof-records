import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse19)
    (cert := [(1, true, 1), (2, true, 2), (3, true, 2), (4, true, 4), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 4), (31, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 1), (47, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 5), (52, true, 2), (53, true, 3), (61, true, 2), (68, true, 2), (74, true, 2), (79, true, 1), (80, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 1), (86, true, 2), (107, true, 2), (108, false, 2), (109, true, 2), (112, true, 2), (113, true, 7), (117, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 ++ [⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse19)
    (cert := [(0, true, 3), (4, true, 3), (6, true, 3), (9, true, 2), (11, true, 3), (15, true, 8), (16, true, 3), (17, true, 28), (18, true, 38), (19, true, 2), (20, true, 1), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 1), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 1), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 1), (38, true, 1), (39, true, 12), (41, true, 8), (54, true, 7), (55, true, 24), (56, true, 45), (57, true, 7), (58, true, 16), (59, true, 11), (60, true, 1), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 1), (68, true, 37), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 1), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 2), (86, true, 2), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 1), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 1), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, false, 37), (110, true, 1), (111, true, 1), (112, true, 8), (114, false, 8), (116, true, 12), (117, true, 76), (118, false, 16), (119, false, 11)])
    (bcert := [(1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1646, false, 1), (1652, false, 1), (1668, false, 1), (1670, false, 1), (1676, false, 1), (1678, false, 1), (1700, false, 1), (1716, false, 1), (1764, false, 1), (1765, false, 1), (1768, false, 1), (1769, false, 1), (1892, false, 1), (1893, false, 1), (1896, false, 1), (1897, false, 1), (2020, false, 1), (2021, false, 1), (2024, false, 1), (2025, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse19_subset r hr


end ProofLab.Erdos1011N41
