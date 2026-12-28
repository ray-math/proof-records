import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse11)
    (cert := [(0, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (9, true, 15), (10, true, 15), (11, true, 15), (13, true, 3), (18, true, 25), (19, true, 5), (20, true, 3), (21, true, 25), (22, true, 5), (24, true, 15), (25, true, 15), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 9), (34, true, 15), (35, true, 9), (44, true, 30), (45, true, 3), (46, true, 15), (47, true, 15), (48, true, 10), (49, true, 20), (50, true, 135), (52, true, 30), (56, true, 150), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 3), (63, true, 33), (72, true, 30), (73, true, 3), (74, true, 3), (75, true, 10), (76, true, 5), (77, true, 10), (78, true, 35), (79, true, 3), (80, true, 3), (81, true, 12), (82, true, 6), (83, true, 3), (84, true, 12), (85, true, 30), (87, true, 35), (88, true, 25), (89, true, 20), (90, true, 35), (91, true, 15), (92, true, 30), (94, true, 60), (95, true, 30), (99, true, 3), (100, true, 3), (102, true, 33), (103, true, 3), (104, true, 9), (105, true, 9), (106, true, 15), (107, true, 3), (109, true, 33), (111, true, 33), (117, true, 3), (118, true, 12), (120, true, 15), (122, true, 12), (123, true, 15), (127, false, 135), (128, true, 30), (129, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse11)
    (cert := [(0, true, 16), (1, true, 4), (2, true, 10), (4, true, 14), (6, true, 2), (7, true, 16), (8, true, 4), (9, true, 14), (10, true, 14), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 12), (19, true, 2), (21, true, 10), (22, true, 4), (23, true, 2), (24, true, 14), (26, true, 2), (27, true, 2), (28, true, 2), (34, true, 14), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (46, true, 14), (47, true, 14), (48, true, 4), (49, true, 10), (50, true, 82), (51, true, 2), (52, true, 14), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 14), (62, true, 14), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 14), (75, true, 4), (76, true, 2), (77, true, 6), (78, true, 16), (81, true, 14), (85, true, 12), (86, true, 2), (87, true, 16), (88, true, 12), (90, true, 10), (91, true, 4), (92, true, 14), (93, true, 2), (94, true, 28), (95, true, 14), (96, true, 2), (97, true, 2), (98, true, 2), (101, true, 14), (104, true, 14), (108, true, 14), (110, true, 14), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (118, true, 7), (119, true, 6), (120, true, 16), (121, true, 16), (122, true, 12), (123, true, 14), (124, true, 2), (127, false, 82), (128, true, 28), (129, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse11_subset r hr


end ProofLab.Erdos1011N41
