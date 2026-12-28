import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse360

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf720 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse360)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (13, true, 18), (20, true, 18), (21, true, 6), (22, true, 8), (23, true, 4), (25, true, 18), (26, true, 2), (27, true, 16), (30, true, 18), (35, true, 18), (38, true, 18), (40, true, 18), (41, true, 18), (42, true, 18), (43, true, 72), (48, true, 144), (50, true, 72), (54, true, 18), (55, true, 18), (58, true, 18), (60, true, 18), (63, true, 18), (66, true, 18), (68, true, 18), (69, true, 18), (70, true, 12), (71, true, 6), (73, true, 18), (75, true, 4), (76, true, 14), (79, true, 18), (82, true, 18), (84, true, 18), (85, true, 18), (87, true, 14), (89, true, 2), (90, true, 20), (92, true, 18), (96, true, 36), (97, true, 18), (98, true, 16), (99, true, 20), (101, true, 2), (102, true, 20), (104, true, 18), (105, true, 18), (107, true, 18), (108, true, 18), (109, true, 18), (110, true, 9), (113, true, 18), (114, true, 18), (115, true, 18), (116, true, 18), (118, true, 18), (121, true, 18), (122, false, 144), (123, false, 72), (125, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse360_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf721 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse360)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 50), (4, true, 50), (6, true, 50), (7, true, 50), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 44), (14, true, 8), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 50), (23, true, 25), (24, true, 2), (25, true, 25), (26, true, 25), (28, true, 2), (29, true, 2), (30, true, 22), (31, true, 30), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 48), (36, true, 2), (37, true, 18), (38, true, 34), (39, true, 4), (40, true, 48), (41, true, 50), (42, true, 50), (44, true, 50), (45, true, 50), (46, true, 50), (47, true, 50), (48, true, 436), (49, true, 2), (50, true, 224), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 52), (56, true, 25), (57, true, 2), (59, true, 25), (60, true, 25), (61, true, 2), (62, true, 2), (63, true, 52), (64, true, 2), (65, true, 2), (66, true, 52), (67, true, 2), (68, true, 52), (69, true, 52), (70, true, 25), (72, true, 2), (74, true, 25), (76, true, 25), (77, true, 2), (78, true, 2), (79, true, 52), (80, true, 2), (81, true, 2), (82, true, 52), (83, true, 2), (84, true, 52), (85, true, 52), (86, true, 2), (87, true, 50), (88, true, 25), (91, true, 2), (92, true, 48), (93, true, 4), (94, true, 25), (95, true, 50), (98, true, 50), (100, true, 25), (103, true, 2), (104, true, 52), (105, true, 52), (106, true, 2), (107, true, 52), (108, true, 52), (109, true, 52), (111, true, 2), (112, true, 23), (113, true, 50), (114, true, 50), (115, true, 48), (116, true, 50), (118, true, 50), (121, true, 50), (122, false, 436), (123, false, 224), (124, true, 150), (125, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse360_subset r hr


end ProofLab.Erdos1011N41
