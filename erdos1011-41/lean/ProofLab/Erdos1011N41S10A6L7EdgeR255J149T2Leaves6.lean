import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse6)
    (cert := [(0, true, 8), (2, true, 42), (3, true, 42), (5, true, 50), (7, true, 50), (8, true, 42), (9, true, 50), (11, true, 42), (13, true, 42), (14, true, 50), (15, true, 50), (16, true, 50), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 50), (37, true, 50), (39, true, 30), (40, true, 22), (45, true, 8), (46, true, 8), (47, true, 4), (48, true, 4), (49, true, 8), (50, true, 42), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 50), (57, true, 42), (60, true, 50), (62, true, 42), (66, true, 50), (68, true, 42), (72, true, 8), (73, true, 64), (74, true, 42), (75, true, 42), (76, true, 18), (77, true, 24), (79, true, 6), (80, true, 2), (82, true, 8), (84, true, 8), (85, true, 8), (94, true, 42), (95, true, 8), (96, true, 6), (97, true, 2), (98, true, 8), (99, true, 8), (103, true, 21), (104, true, 50), (105, true, 50), (106, true, 50), (107, true, 50), (108, true, 42), (109, true, 8), (111, true, 30), (112, false, 22), (114, true, 50), (115, true, 50), (116, true, 50), (117, true, 50), (118, true, 50), (119, true, 156), (120, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse6)
    (cert := [(0, true, 70), (1, true, 42), (2, true, 70), (4, true, 28), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 42), (13, true, 70), (14, true, 70), (15, true, 70), (22, true, 28), (23, true, 28), (24, true, 28), (25, true, 28), (30, true, 34), (36, true, 28), (38, true, 28), (41, true, 70), (42, true, 70), (43, true, 168), (44, true, 28), (51, true, 34), (57, true, 42), (58, true, 42), (59, true, 14), (61, true, 42), (62, true, 14), (63, true, 42), (64, true, 28), (65, true, 28), (67, true, 34), (69, true, 98), (70, true, 56), (71, true, 56), (75, true, 28), (76, true, 42), (77, true, 42), (78, true, 14), (79, true, 56), (81, true, 56), (83, true, 14), (84, true, 14), (86, true, 30), (87, true, 4), (88, true, 6), (89, true, 28), (90, true, 34), (91, true, 70), (92, true, 2), (93, true, 32), (100, true, 27), (101, true, 1), (102, true, 7), (104, true, 42), (105, true, 70), (108, true, 70), (112, true, 140), (113, false, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse6_subset r hr


end ProofLab.Erdos1011N41
