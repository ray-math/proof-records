import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse354

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf708 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse354)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (13, true, 20), (20, true, 2), (21, true, 8), (22, true, 10), (23, true, 22), (25, true, 22), (26, true, 22), (29, true, 20), (33, true, 18), (34, true, 2), (37, true, 14), (38, true, 6), (39, true, 20), (40, true, 22), (41, true, 200), (42, true, 22), (43, true, 22), (44, true, 88), (45, true, 44), (50, true, 20), (52, true, 22), (55, true, 22), (56, true, 66), (59, true, 22), (62, true, 20), (65, true, 20), (67, true, 4), (68, true, 16), (69, true, 20), (70, true, 22), (74, true, 22), (75, true, 22), (78, true, 20), (81, true, 20), (83, true, 12), (84, true, 8), (85, true, 20), (88, true, 44), (91, true, 20), (92, true, 22), (94, true, 22), (95, true, 22), (96, true, 44), (99, true, 22), (101, true, 20), (103, true, 20), (105, true, 2), (106, true, 4), (108, true, 14), (109, true, 20), (110, true, 20), (111, true, 9), (112, true, 2), (115, true, 22), (116, true, 22), (117, true, 22), (118, true, 22), (120, true, 22), (122, false, 22), (123, false, 200), (124, true, 44), (125, true, 132), (126, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse354_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf709 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse354)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (6, true, 38), (7, true, 38), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (14, true, 46), (15, true, 8), (16, true, 8), (17, true, 4), (18, true, 4), (19, true, 8), (20, true, 6), (21, true, 34), (22, true, 6), (23, true, 19), (24, true, 8), (25, true, 19), (26, true, 19), (27, true, 8), (28, true, 8), (30, true, 46), (31, true, 8), (32, true, 8), (33, true, 16), (34, true, 30), (35, true, 8), (36, true, 46), (39, true, 46), (40, true, 38), (41, true, 502), (42, true, 38), (43, true, 38), (44, true, 38), (45, true, 394), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 46), (51, true, 19), (53, true, 8), (54, true, 19), (57, true, 19), (58, true, 394), (59, true, 356), (60, true, 8), (61, true, 8), (62, true, 46), (63, true, 8), (64, true, 8), (65, true, 46), (66, true, 8), (67, true, 46), (69, true, 46), (71, true, 19), (72, true, 8), (73, true, 19), (75, true, 19), (76, true, 8), (77, true, 8), (78, true, 46), (79, true, 8), (80, true, 8), (81, true, 46), (82, true, 8), (83, true, 24), (84, true, 22), (85, true, 46), (86, true, 8), (87, true, 38), (89, true, 19), (90, true, 8), (91, true, 46), (92, true, 38), (93, true, 19), (97, true, 19), (98, true, 38), (100, true, 8), (102, true, 46), (103, true, 46), (104, true, 8), (105, true, 6), (106, true, 2), (107, true, 38), (109, true, 46), (110, true, 46), (113, true, 8), (114, true, 11), (115, true, 38), (116, true, 38), (117, true, 30), (118, true, 38), (120, true, 38), (122, false, 356), (123, false, 502), (124, true, 394), (125, true, 114), (126, true, 394)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse354_subset r hr


end ProofLab.Erdos1011N41
