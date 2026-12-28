import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse407

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf814 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse407)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (13, true, 16), (14, true, 4), (23, true, 20), (24, true, 22), (27, true, 22), (28, true, 22), (34, true, 20), (38, true, 18), (39, true, 2), (41, true, 6), (42, true, 4), (44, true, 10), (46, true, 2), (48, true, 18), (49, true, 178), (50, true, 22), (51, true, 22), (53, true, 22), (54, true, 22), (55, true, 88), (61, true, 20), (63, true, 22), (66, true, 22), (67, true, 66), (72, true, 20), (76, true, 20), (78, true, 18), (79, true, 2), (80, true, 20), (81, true, 22), (85, true, 22), (86, true, 22), (89, true, 20), (92, true, 20), (94, true, 20), (95, true, 20), (100, true, 44), (102, true, 20), (103, true, 22), (104, true, 22), (106, true, 22), (107, true, 44), (110, true, 22), (112, true, 20), (114, true, 20), (116, true, 2), (118, true, 18), (119, true, 20), (120, true, 4), (122, true, 12), (123, true, 4), (124, true, 9), (125, true, 2), (128, true, 22), (129, true, 22), (130, true, 22), (131, true, 22), (134, true, 44), (135, false, 178), (136, true, 132), (137, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse407_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf815 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse407)
    (cert := [(0, true, 50), (1, true, 4), (2, true, 50), (3, true, 46), (4, true, 50), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (15, true, 8), (16, true, 46), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 42), (22, true, 12), (24, true, 25), (25, true, 4), (26, true, 25), (29, true, 25), (30, true, 4), (31, true, 4), (32, true, 42), (33, true, 6), (35, true, 6), (36, true, 4), (37, true, 4), (38, true, 16), (39, true, 38), (40, true, 4), (41, true, 46), (43, true, 8), (45, true, 20), (47, true, 34), (49, true, 352), (50, true, 50), (51, true, 50), (52, true, 25), (53, true, 50), (54, true, 50), (55, true, 50), (56, true, 368), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 54), (63, true, 25), (64, true, 4), (65, true, 25), (68, true, 25), (69, true, 25), (70, true, 4), (71, true, 4), (73, true, 54), (74, true, 4), (75, true, 4), (76, true, 54), (77, true, 4), (79, true, 54), (80, true, 54), (82, true, 25), (83, true, 4), (84, true, 25), (86, true, 25), (87, true, 4), (88, true, 4), (89, true, 54), (90, true, 4), (91, true, 4), (92, true, 54), (93, true, 4), (94, true, 54), (96, true, 54), (97, true, 4), (98, true, 25), (99, true, 50), (101, true, 4), (102, true, 54), (103, true, 50), (105, true, 25), (107, true, 25), (108, true, 25), (109, true, 25), (111, true, 4), (113, true, 54), (114, true, 54), (115, true, 4), (117, true, 12), (118, true, 42), (119, true, 54), (121, true, 54), (126, true, 4), (127, true, 21), (128, true, 46), (129, true, 50), (130, true, 50), (131, true, 50), (134, true, 125), (135, false, 352), (136, true, 150), (137, true, 25), (138, false, 368)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse407_subset r hr


end ProofLab.Erdos1011N41
