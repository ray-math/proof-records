import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse35

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse35)
    (cert := [(0, true, 50), (1, true, 25), (2, true, 4), (3, true, 50), (4, true, 25), (5, true, 25), (6, true, 46), (7, true, 50), (8, true, 50), (9, true, 50), (10, true, 50), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 8), (17, true, 46), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 54), (24, true, 25), (25, true, 4), (26, true, 25), (27, true, 25), (28, true, 4), (29, true, 4), (30, true, 54), (32, true, 4), (33, true, 4), (34, true, 54), (37, true, 4), (38, true, 54), (42, true, 34), (43, true, 20), (44, true, 190), (45, true, 50), (47, true, 25), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 54), (53, true, 25), (55, true, 4), (56, true, 25), (57, true, 25), (59, true, 4), (60, true, 4), (61, true, 54), (62, true, 4), (63, true, 4), (64, true, 54), (65, true, 4), (66, true, 54), (67, true, 8), (68, true, 46), (69, true, 25), (71, true, 4), (73, true, 25), (74, true, 25), (75, true, 4), (76, true, 4), (77, true, 54), (79, true, 4), (80, true, 4), (81, true, 54), (83, true, 4), (84, true, 54), (86, true, 24), (87, true, 30), (88, true, 4), (89, true, 25), (91, true, 50), (92, true, 4), (93, true, 54), (95, true, 50), (97, true, 25), (99, true, 25), (100, true, 50), (101, true, 4), (102, true, 54), (104, true, 48), (106, true, 6), (109, true, 4), (110, true, 54), (112, true, 2), (113, true, 46), (114, true, 6), (115, true, 18), (116, true, 36), (117, true, 4), (118, true, 21), (120, true, 46), (121, true, 50), (122, true, 50), (123, true, 50), (125, true, 75), (126, false, 190), (128, true, 50), (129, true, 50), (130, false, 605)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse35_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse35)
    (cert := [(0, true, 22), (1, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (17, true, 18), (23, true, 18), (24, true, 11), (26, true, 11), (27, true, 11), (31, true, 18), (35, true, 4), (36, true, 14), (39, true, 6), (40, true, 4), (41, true, 8), (43, true, 18), (44, true, 158), (45, true, 22), (46, true, 22), (47, true, 22), (52, true, 18), (54, true, 11), (56, true, 11), (58, true, 11), (61, true, 18), (64, true, 18), (66, true, 18), (68, true, 18), (70, true, 11), (72, true, 11), (74, true, 11), (78, true, 18), (82, true, 18), (85, true, 18), (87, true, 18), (89, true, 11), (90, true, 22), (94, true, 18), (95, true, 22), (96, true, 11), (98, true, 22), (100, true, 11), (103, true, 18), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 2), (108, true, 4), (111, true, 18), (114, true, 18), (115, true, 14), (116, true, 4), (118, true, 7), (119, true, 4), (120, true, 22), (121, true, 22), (122, true, 22), (123, true, 22), (125, true, 66), (126, false, 158), (128, true, 22), (129, true, 22), (130, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse35_subset r hr


end ProofLab.Erdos1011N41
