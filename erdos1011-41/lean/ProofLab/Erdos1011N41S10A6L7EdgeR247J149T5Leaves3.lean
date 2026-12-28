import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T5Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse3)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (9, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (27, true, 1), (32, true, 1), (34, true, 1), (39, true, 3), (40, true, 3), (50, true, 3), (53, true, 33), (56, true, 1), (62, true, 1), (64, true, 1), (68, true, 6), (76, true, 1), (78, true, 3), (79, true, 1), (80, true, 3), (82, true, 6), (84, true, 1), (89, true, 3), (90, true, 3), (91, true, 1), (93, true, 1), (95, true, 2), (96, true, 2), (97, true, 3), (99, true, 6), (101, true, 3), (102, true, 3), (103, true, 6), (106, true, 3), (107, true, 3), (109, true, 12), (117, true, 1), (119, true, 2), (121, true, 3), (123, true, 3), (126, true, 3), (127, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 5 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse3)
    (cert := [(0, true, 808), (3, true, 808), (4, true, 76), (7, true, 338), (8, true, 394), (9, true, 808), (10, true, 808), (11, true, 714), (14, true, 808), (15, true, 808), (16, true, 808), (17, true, 94), (18, true, 56), (19, true, 38), (20, true, 94), (21, true, 94), (22, true, 94), (23, true, 94), (24, true, 94), (25, true, 94), (26, true, 94), (27, true, 357), (28, true, 94), (29, true, 94), (30, true, 94), (31, true, 94), (32, true, 357), (33, true, 94), (35, true, 357), (36, true, 94), (37, true, 94), (38, true, 94), (39, true, 204), (41, true, 94), (42, true, 94), (43, true, 94), (44, true, 2), (45, true, 92), (46, true, 38), (47, true, 56), (48, true, 714), (49, true, 714), (50, true, 714), (51, true, 808), (52, true, 188), (54, true, 714), (55, true, 94), (56, true, 357), (57, true, 94), (58, true, 94), (59, true, 94), (60, true, 94), (61, true, 357), (63, true, 94), (64, true, 357), (65, true, 94), (66, true, 94), (67, true, 94), (69, true, 102), (70, true, 102), (71, true, 94), (72, true, 94), (73, true, 94), (74, true, 94), (75, true, 94), (76, true, 357), (77, true, 94), (78, true, 714), (80, true, 357), (81, true, 94), (83, true, 204), (84, true, 357), (85, true, 94), (86, true, 94), (87, true, 56), (88, true, 38), (90, true, 714), (91, true, 357), (92, true, 94), (93, true, 263), (94, true, 94), (95, true, 357), (97, true, 714), (98, true, 94), (100, true, 204), (102, true, 298), (104, true, 204), (105, true, 94), (106, true, 204), (108, true, 510), (110, true, 408), (111, true, 94), (112, true, 94), (113, true, 36), (114, true, 58), (115, true, 94), (116, true, 94), (117, true, 102), (118, true, 255), (120, true, 808), (121, true, 714), (122, true, 714), (123, true, 714), (124, true, 714), (125, true, 94), (126, true, 3138), (127, true, 714)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
