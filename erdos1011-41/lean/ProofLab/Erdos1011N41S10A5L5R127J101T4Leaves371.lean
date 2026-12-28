import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse371

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf742 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse371)
    (cert := [(3, true, 176), (4, true, 176), (5, true, 176), (9, true, 176), (10, true, 176), (11, true, 176), (12, true, 128), (15, true, 128), (17, true, 99), (18, true, 99), (21, true, 77), (22, true, 22), (23, true, 112), (25, true, 16), (26, true, 128), (27, true, 32), (28, true, 96), (29, true, 80), (30, true, 48), (31, true, 176), (33, true, 176), (34, true, 176), (35, true, 176), (36, true, 1104), (38, true, 176), (39, true, 176), (40, true, 176), (41, true, 128), (44, true, 99), (45, true, 99), (46, true, 99), (50, true, 128), (51, true, 48), (52, true, 80), (54, true, 128), (56, true, 128), (57, true, 33), (59, true, 66), (60, true, 99), (64, true, 99), (66, true, 128), (67, true, 128), (70, true, 128), (72, true, 128), (73, true, 154), (74, true, 121), (76, true, 128), (80, true, 77), (81, true, 77), (82, true, 77), (83, true, 44), (84, true, 22), (87, true, 176), (88, true, 55), (89, true, 33), (90, true, 11), (92, true, 22), (95, true, 128), (97, true, 128), (98, true, 16), (99, true, 64), (100, true, 48), (101, true, 32), (102, true, 96), (105, true, 128), (107, true, 11), (110, true, 29), (111, true, 48), (112, true, 176), (113, true, 176), (114, true, 176), (115, true, 176), (116, true, 176), (118, true, 176), (121, true, 176), (122, false, 1104), (124, true, 528), (125, true, 352)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse371_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf743 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse371)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 7), (5, true, 20), (6, true, 7), (7, true, 13), (8, true, 13), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 7), (14, true, 7), (16, true, 20), (19, true, 16), (20, true, 4), (22, true, 20), (24, true, 7), (26, true, 7), (27, true, 7), (29, true, 7), (31, true, 20), (32, true, 93), (33, true, 20), (37, true, 20), (42, true, 7), (43, true, 20), (45, true, 20), (47, true, 20), (48, true, 2), (49, true, 5), (52, true, 7), (53, true, 7), (55, true, 7), (58, true, 20), (60, true, 8), (61, true, 4), (62, true, 8), (63, true, 20), (65, true, 7), (68, true, 7), (69, true, 7), (71, true, 7), (75, true, 40), (77, true, 6), (78, true, 1), (79, true, 4), (80, true, 24), (83, true, 20), (85, true, 20), (86, true, 20), (89, true, 4), (90, true, 16), (91, true, 20), (93, true, 6), (94, true, 1), (96, true, 7), (98, true, 4), (100, true, 3), (102, true, 4), (103, true, 3), (104, true, 5), (106, true, 2), (108, true, 7), (109, true, 3), (112, true, 20), (113, true, 20), (114, true, 13), (115, true, 20), (116, true, 20), (118, true, 20), (121, true, 20), (122, true, 20), (123, false, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse371_subset r hr


end ProofLab.Erdos1011N41
