import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse9)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (42, true, 1), (43, true, 1), (48, true, 1), (55, true, 11), (70, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (85, true, 2), (86, true, 1), (87, true, 1), (96, true, 1), (97, true, 1), (103, true, 2), (106, true, 1), (107, true, 1), (109, true, 2), (112, true, 4), (120, true, 1), (126, true, 1), (130, true, 1), (133, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse9)
    (cert := [(0, true, 5040), (5, true, 5782), (6, true, 3682), (8, true, 2100), (9, true, 5040), (10, true, 2205), (13, true, 5782), (14, true, 5040), (17, true, 5782), (18, true, 5782), (19, true, 5782), (20, true, 742), (21, true, 742), (22, true, 742), (23, true, 742), (24, true, 742), (25, true, 616), (26, true, 126), (27, true, 588), (28, true, 154), (29, true, 742), (30, true, 945), (31, true, 945), (32, true, 742), (33, true, 742), (34, true, 945), (35, true, 742), (36, true, 742), (37, true, 742), (38, true, 945), (39, true, 742), (40, true, 742), (41, true, 742), (42, true, 720), (44, true, 742), (45, true, 742), (46, true, 742), (47, true, 3577), (48, true, 5782), (49, true, 5782), (50, true, 3689), (51, true, 5040), (52, true, 742), (53, true, 5040), (54, true, 945), (56, true, 5782), (57, true, 945), (58, true, 742), (59, true, 742), (60, true, 945), (61, true, 742), (62, true, 742), (63, true, 742), (64, true, 945), (65, true, 434), (66, true, 308), (67, true, 742), (68, true, 154), (69, true, 588), (71, true, 720), (72, true, 588), (73, true, 154), (74, true, 742), (75, true, 742), (76, true, 742), (77, true, 1890), (78, true, 4095), (79, true, 4095), (80, true, 1890), (81, true, 742), (82, true, 1890), (83, true, 742), (84, true, 720), (86, true, 2205), (87, true, 3780), (88, true, 742), (89, true, 1575), (90, true, 315), (91, true, 742), (92, true, 1890), (93, true, 742), (94, true, 630), (95, true, 315), (96, true, 1148), (97, true, 4837), (98, true, 1890), (99, true, 1890), (100, true, 945), (101, true, 742), (102, true, 720), (104, true, 742), (105, true, 720), (108, true, 742), (110, true, 720), (111, true, 2160), (113, true, 3600), (114, true, 742), (115, true, 742), (116, true, 588), (117, true, 154), (118, true, 742), (119, true, 945), (121, true, 720), (122, true, 855), (123, true, 5782), (124, true, 5040), (125, true, 5782), (126, true, 5040), (127, true, 5040), (128, true, 742), (130, true, 18830), (131, true, 5040), (132, true, 5040), (133, true, 5782)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
