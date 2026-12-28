import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 1716), (1, true, 44), (4, true, 1716), (6, true, 572), (7, true, 1452), (8, true, 836), (9, true, 1100), (10, true, 88), (11, true, 1716), (12, true, 176), (14, true, 1628), (15, true, 1628), (16, true, 2442), (17, true, 1716), (18, true, 1716), (19, true, 1322), (20, true, 88), (21, true, 88), (22, true, 88), (23, true, 88), (24, true, 88), (25, true, 88), (26, true, 88), (27, true, 88), (28, true, 88), (30, true, 394), (31, true, 88), (32, true, 88), (33, true, 88), (34, true, 88), (36, true, 394), (37, true, 88), (38, true, 394), (40, true, 88), (41, true, 88), (42, true, 88), (43, true, 1628), (44, true, 1628), (45, true, 814), (46, true, 88), (47, true, 88), (48, true, 88), (49, true, 88), (50, true, 88), (51, true, 24222), (54, true, 88), (56, true, 394), (57, true, 88), (58, true, 88), (59, true, 88), (60, true, 88), (61, true, 26), (62, true, 368), (63, true, 88), (64, true, 394), (66, true, 88), (67, true, 88), (68, true, 88), (69, true, 4070), (71, true, 88), (72, true, 88), (73, true, 88), (74, true, 88), (75, true, 88), (77, true, 394), (78, true, 88), (79, true, 1628), (80, true, 1234), (82, true, 1602), (83, true, 88), (84, true, 4070), (86, true, 394), (88, true, 88), (89, true, 88), (90, true, 88), (91, true, 1716), (92, true, 254), (94, true, 1628), (95, true, 866), (96, true, 88), (97, true, 394), (98, true, 1234), (99, true, 192), (101, true, 1322), (102, true, 1716), (103, true, 88), (104, true, 4070), (106, true, 1188), (107, true, 1342), (108, true, 1628), (110, true, 4070), (112, true, 88), (113, true, 1628), (114, true, 814), (115, true, 1628), (116, true, 8140), (118, true, 88), (119, true, 88), (120, true, 88), (121, true, 88), (122, true, 88), (123, true, 394), (124, true, 1641), (125, true, 1716), (126, true, 1628), (127, true, 792), (128, true, 1628), (129, true, 1628), (130, true, 88), (132, false, 24222)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (4, true, 2), (5, true, 3), (6, true, 3), (7, true, 3), (13, true, 2), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 2), (29, true, 1), (35, true, 1), (39, true, 1), (44, true, 3), (45, true, 3), (52, true, 3), (53, true, 33), (55, true, 1), (62, true, 1), (65, true, 1), (70, true, 6), (76, true, 1), (79, true, 1), (80, true, 3), (81, true, 3), (85, true, 6), (87, true, 1), (93, true, 2), (94, true, 3), (95, true, 2), (97, true, 1), (98, true, 3), (100, true, 1), (101, true, 1), (102, true, 2), (105, true, 6), (106, true, 3), (108, true, 3), (109, true, 3), (111, true, 3), (113, true, 6), (117, true, 12), (123, true, 1), (124, true, 2), (125, true, 3), (127, true, 3), (128, true, 3), (132, true, 3), (133, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
