import ProofLab.Erdos1011N41S10A5L7R247J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse0)
    (cert := [(0, true, 26), (2, true, 26), (5, true, 26), (7, true, 26), (8, true, 16), (9, true, 26), (10, true, 27), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 20), (15, true, 26), (16, true, 26), (17, true, 6), (23, true, 26), (24, true, 6), (26, true, 6), (27, true, 26), (30, true, 6), (31, true, 26), (35, true, 26), (37, true, 6), (46, true, 32), (47, true, 85), (49, true, 32), (51, true, 33), (53, true, 26), (54, true, 6), (59, true, 6), (61, true, 26), (70, true, 32), (74, true, 64), (76, true, 14), (77, true, 14), (78, true, 4), (81, true, 32), (86, true, 47), (87, true, 17), (90, true, 32), (91, true, 32), (93, true, 8), (94, true, 20), (95, true, 27), (96, true, 9), (97, true, 32), (102, true, 12), (104, true, 20), (105, true, 26), (106, true, 6), (107, true, 12), (108, true, 20), (111, true, 6), (112, true, 26), (119, true, 16), (120, true, 26), (121, true, 26), (123, true, 6), (124, true, 26), (126, false, 33), (127, false, 85)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse0)
    (cert := [(0, true, 51), (1, true, 6), (3, true, 18), (4, true, 63), (6, true, 15), (7, true, 21), (11, true, 54), (12, true, 63), (15, true, 63), (16, true, 63), (17, true, 21), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 84), (25, true, 84), (28, true, 6), (29, true, 63), (31, true, 21), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 21), (36, true, 63), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 84), (48, true, 11), (49, true, 73), (50, true, 372), (52, true, 6), (55, true, 84), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 63), (60, true, 21), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (71, true, 84), (72, true, 80), (73, true, 11), (74, true, 11), (75, true, 66), (77, true, 42), (79, true, 42), (80, true, 51), (81, true, 22), (82, true, 11), (83, true, 29), (84, true, 95), (85, true, 44), (88, true, 26), (89, true, 15), (90, true, 95), (91, true, 84), (92, true, 6), (95, true, 168), (97, true, 63), (98, true, 21), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 63), (103, true, 21), (105, true, 45), (106, true, 39), (107, true, 21), (109, true, 63), (110, true, 21), (113, true, 63), (114, true, 6), (115, true, 6), (116, true, 6), (117, true, 6), (118, true, 6), (119, true, 42), (121, true, 69), (122, true, 48), (123, true, 69), (124, true, 63), (125, true, 6), (128, false, 372)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
