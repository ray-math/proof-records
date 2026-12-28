import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse38)
    (cert := [(0, true, 4), (1, true, 50), (2, true, 50), (3, true, 50), (4, true, 46), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 46), (15, true, 8), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 8), (21, true, 46), (22, true, 25), (23, true, 4), (24, true, 25), (25, true, 25), (26, true, 4), (27, true, 4), (28, true, 18), (29, true, 36), (30, true, 4), (31, true, 4), (32, true, 46), (33, true, 8), (35, true, 4), (37, true, 24), (38, true, 30), (39, true, 2), (40, true, 10), (41, true, 42), (43, true, 50), (44, true, 194), (45, true, 50), (46, true, 50), (47, true, 50), (48, true, 526), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (55, true, 54), (56, true, 25), (57, true, 4), (58, true, 25), (59, true, 50), (60, true, 25), (61, true, 4), (62, true, 4), (64, true, 54), (65, true, 4), (66, true, 4), (67, true, 54), (68, true, 4), (70, true, 54), (72, true, 54), (73, true, 25), (74, true, 4), (75, true, 25), (76, true, 25), (77, true, 4), (78, true, 4), (80, true, 54), (81, true, 4), (82, true, 4), (83, true, 54), (84, true, 4), (86, true, 54), (88, true, 54), (89, true, 4), (90, true, 25), (91, true, 25), (92, true, 25), (93, true, 4), (94, true, 54), (95, true, 25), (96, true, 50), (97, true, 25), (98, true, 50), (99, true, 4), (101, true, 54), (103, true, 54), (104, true, 4), (105, true, 16), (106, true, 38), (107, true, 54), (108, true, 54), (111, true, 4), (112, true, 21), (114, true, 50), (115, true, 46), (116, true, 50), (117, true, 50), (119, true, 150), (120, true, 50), (121, false, 194), (122, true, 50), (123, false, 526)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse38_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse38)
    (cert := [(1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (13, true, 10), (14, true, 8), (21, true, 18), (22, true, 11), (24, true, 11), (25, true, 11), (28, true, 4), (29, true, 14), (32, true, 14), (34, true, 4), (36, true, 12), (38, true, 6), (39, true, 8), (40, true, 4), (41, true, 4), (42, true, 2), (43, true, 22), (44, true, 158), (45, true, 22), (46, true, 22), (47, true, 22), (49, true, 22), (54, true, 18), (56, true, 11), (58, true, 11), (59, true, 22), (60, true, 11), (63, true, 18), (67, true, 18), (69, true, 18), (71, true, 18), (73, true, 11), (75, true, 11), (76, true, 11), (79, true, 18), (83, true, 18), (85, true, 18), (87, true, 18), (90, true, 11), (91, true, 11), (92, true, 11), (94, true, 18), (95, true, 11), (96, true, 22), (97, true, 11), (98, true, 22), (100, true, 18), (102, true, 18), (106, true, 18), (107, true, 18), (109, true, 14), (110, true, 4), (112, true, 7), (113, true, 4), (114, true, 22), (115, true, 22), (116, true, 22), (117, true, 22), (119, true, 66), (120, true, 22), (121, false, 158), (122, true, 22), (123, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse38_subset r hr


end ProofLab.Erdos1011N41
