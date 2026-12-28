import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse25)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 5), (6, true, 10), (7, true, 5), (9, true, 10), (10, true, 10), (11, true, 7), (12, true, 3), (14, true, 10), (16, true, 3), (18, true, 3), (19, true, 5), (20, true, 3), (21, true, 2), (23, true, 5), (25, true, 3), (27, true, 3), (28, true, 3), (30, true, 2), (31, true, 1), (39, true, 7), (41, true, 3), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 5), (50, true, 5), (51, true, 5), (53, true, 3), (56, true, 3), (58, true, 3), (61, true, 2), (62, true, 1), (63, true, 5), (66, true, 5), (67, true, 5), (71, true, 3), (73, true, 3), (76, true, 3), (79, true, 3), (80, true, 5), (83, true, 5), (84, true, 5), (85, true, 3), (89, true, 5), (91, true, 10), (94, true, 10), (95, true, 5), (99, true, 2), (100, true, 1), (102, true, 2), (103, true, 1), (105, true, 3), (108, true, 3), (109, true, 3), (113, true, 3), (114, true, 2), (115, true, 10), (116, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (123, true, 7), (124, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse25)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 1092), (3, true, 1092), (5, true, 1008), (8, true, 1008), (10, true, 1092), (13, true, 1092), (14, true, 1092), (15, true, 416), (17, true, 416), (19, true, 588), (21, true, 588), (22, true, 588), (24, true, 416), (26, true, 416), (28, true, 416), (29, true, 416), (32, true, 504), (33, true, 1092), (34, true, 1092), (35, true, 1092), (36, true, 1092), (37, true, 1092), (38, true, 1092), (40, true, 416), (48, true, 588), (49, true, 588), (51, true, 588), (52, true, 416), (54, true, 104), (55, true, 104), (57, true, 208), (58, true, 260), (59, true, 156), (60, true, 416), (63, true, 336), (64, true, 252), (65, true, 588), (68, true, 504), (69, true, 84), (70, true, 416), (72, true, 260), (74, true, 156), (75, true, 104), (77, true, 312), (78, true, 416), (80, true, 1092), (81, true, 504), (82, true, 84), (86, true, 156), (87, true, 260), (88, true, 504), (89, true, 504), (90, true, 504), (92, true, 168), (93, true, 84), (96, true, 924), (97, true, 756), (98, true, 84), (100, true, 156), (101, true, 260), (104, true, 416), (106, true, 416), (107, true, 416), (110, true, 416), (111, true, 42), (112, true, 187), (114, true, 317), (116, true, 1092), (117, true, 1092), (118, true, 1092), (119, true, 1092), (120, true, 7056)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse25_subset r hr


end ProofLab.Erdos1011N41
