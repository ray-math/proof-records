import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse2)
    (cert := [(9, true, 2), (12, true, 4), (33, true, 2), (40, true, 10), (45, true, 2), (52, true, 2), (60, true, 2), (61, true, 12), (66, true, 2), (70, true, 2), (73, true, 2), (79, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (91, true, 4), (103, true, 1), (118, true, 10), (121, false, 2), (123, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse2)
    (cert := [(0, true, 292), (1, true, 878), (2, true, 878), (3, true, 1170), (4, true, 1044), (5, true, 878), (6, true, 1170), (7, true, 1004), (8, true, 878), (10, true, 1004), (11, true, 1170), (12, true, 1004), (13, true, 166), (14, true, 84), (15, true, 42), (16, true, 292), (17, true, 292), (18, true, 292), (19, true, 292), (20, true, 214), (21, true, 214), (22, true, 126), (23, true, 214), (24, true, 214), (25, true, 126), (26, true, 166), (27, true, 126), (28, true, 126), (29, true, 166), (30, true, 292), (31, true, 166), (32, true, 126), (34, true, 166), (35, true, 292), (36, true, 124), (37, true, 168), (38, true, 1170), (39, true, 214), (41, true, 214), (42, true, 1044), (43, true, 126), (44, true, 214), (45, true, 6364), (46, true, 292), (47, true, 120), (48, true, 172), (49, true, 292), (50, true, 292), (51, true, 126), (53, true, 292), (54, true, 292), (55, true, 292), (56, true, 292), (57, true, 1004), (58, true, 428), (59, true, 664), (62, true, 1004), (63, true, 1170), (64, true, 454), (65, true, 638), (67, true, 402), (68, true, 26), (69, true, 126), (71, true, 694), (72, true, 398), (74, true, 292), (75, true, 136), (76, true, 376), (77, true, 52), (78, true, 214), (79, true, 1258), (80, true, 720), (81, true, 166), (82, true, 720), (83, true, 506), (84, true, 166), (85, true, 292), (86, true, 166), (89, true, 126), (92, true, 878), (93, true, 166), (94, true, 292), (95, true, 166), (96, true, 2), (97, true, 290), (98, true, 292), (99, true, 166), (100, true, 292), (101, true, 166), (102, true, 214), (104, true, 225), (105, true, 1044), (106, true, 1170), (107, true, 1170), (108, true, 1044), (109, true, 878), (110, true, 166), (111, true, 126), (112, false, 292), (113, false, 166), (114, false, 166), (115, false, 292), (116, false, 166), (117, true, 1170), (120, true, 1044), (121, false, 6578), (122, true, 1004), (123, true, 2174)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
