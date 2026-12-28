import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2)
    (cert := [(0, true, 48), (1, true, 48), (3, true, 48), (7, true, 48), (8, true, 48), (9, true, 48), (10, true, 588), (11, true, 48), (12, true, 48), (13, true, 48), (15, true, 48), (16, true, 36), (17, true, 48), (18, true, 48), (19, true, 48), (35, true, 48), (36, true, 12), (37, true, 24), (38, true, 48), (39, true, 12), (40, true, 24), (45, true, 2), (56, true, 48), (57, true, 1128), (60, true, 552), (62, true, 540), (65, true, 84), (66, true, 540), (67, true, 84), (72, true, 2), (80, true, 2), (81, true, 36), (82, true, 48), (83, true, 36), (84, true, 48), (89, true, 2), (90, true, 48), (91, true, 36), (96, true, 168), (97, true, 168), (98, true, 84), (101, true, 2), (102, true, 2), (107, true, 2), (110, true, 2), (111, true, 48), (113, true, 38), (118, true, 2), (120, true, 2), (122, true, 42), (124, true, 44), (125, true, 1), (127, true, 41), (128, true, 48), (129, true, 48), (134, false, 540), (135, false, 540), (138, false, 2), (139, true, 552), (140, true, 48), (141, true, 1128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2)
    (cert := [(0, true, 1468), (2, true, 392), (4, true, 436), (5, true, 1468), (6, true, 632), (7, true, 316), (8, true, 444), (9, true, 1468), (11, true, 1468), (12, true, 888), (13, true, 1340), (14, true, 234), (16, true, 670), (17, true, 1468), (18, true, 1468), (19, true, 1468), (20, true, 128), (21, true, 128), (22, true, 128), (23, true, 128), (24, true, 68), (25, true, 60), (26, true, 128), (27, true, 128), (28, true, 128), (29, true, 128), (30, true, 128), (31, true, 128), (32, true, 128), (33, true, 128), (34, true, 128), (35, true, 1340), (36, true, 670), (38, true, 1340), (39, true, 670), (41, true, 128), (42, true, 128), (43, true, 128), (44, true, 1106), (46, true, 128), (47, true, 128), (48, true, 128), (49, true, 128), (50, true, 128), (51, true, 13942), (52, true, 1340), (53, true, 1340), (54, true, 1468), (55, true, 1468), (58, true, 128), (59, true, 128), (61, true, 128), (63, true, 128), (64, true, 128), (65, true, 2010), (66, true, 12602), (67, true, 2010), (68, true, 128), (69, true, 128), (70, true, 128), (71, true, 1106), (73, true, 128), (74, true, 128), (75, true, 128), (76, true, 60), (77, true, 68), (78, true, 128), (79, true, 1106), (81, true, 670), (82, true, 1340), (83, true, 670), (84, true, 1340), (85, true, 128), (86, true, 128), (87, true, 32), (88, true, 1074), (90, true, 1340), (91, true, 670), (92, true, 128), (93, true, 128), (94, true, 128), (95, true, 128), (96, true, 4020), (97, true, 4020), (98, true, 2010), (99, true, 128), (100, true, 1106), (103, true, 1106), (104, true, 128), (105, true, 234), (106, true, 872), (108, true, 128), (109, true, 1106), (112, true, 3116), (114, true, 128), (115, true, 128), (116, true, 128), (117, true, 128), (119, true, 1106), (120, true, 1106), (121, true, 128), (123, true, 3116), (125, true, 101), (126, true, 904), (128, true, 1468), (129, true, 1340), (130, true, 1024), (131, true, 452), (132, true, 1340), (133, true, 128), (134, false, 128), (135, false, 12602), (138, true, 18452)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
