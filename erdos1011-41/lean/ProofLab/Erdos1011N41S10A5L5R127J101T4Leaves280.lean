import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse280

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf560 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse280)
    (cert := [(0, true, 9), (3, true, 9), (4, true, 9), (6, true, 9), (7, true, 9), (9, true, 9), (10, true, 9), (12, true, 45), (13, true, 54), (14, true, 54), (16, true, 41), (17, true, 13), (19, true, 41), (20, true, 8), (21, true, 5), (22, true, 9), (23, true, 9), (24, true, 36), (26, true, 54), (28, true, 9), (29, true, 9), (30, true, 9), (31, true, 9), (32, true, 9), (33, true, 9), (34, true, 54), (36, true, 54), (37, true, 207), (38, true, 423), (39, true, 252), (41, true, 261), (42, true, 153), (43, true, 54), (46, true, 54), (47, true, 54), (48, true, 54), (50, true, 99), (51, true, 54), (53, true, 54), (55, true, 54), (57, true, 54), (61, true, 54), (62, true, 33), (64, true, 21), (65, true, 54), (66, true, 153), (68, true, 54), (71, true, 54), (73, true, 54), (75, true, 54), (76, true, 28), (77, true, 41), (78, true, 32), (79, true, 7), (81, true, 54), (82, true, 41), (84, true, 67), (85, true, 32), (86, true, 41), (88, true, 45), (89, true, 108), (91, true, 9), (92, true, 45), (93, true, 54), (96, true, 54), (98, true, 54), (101, true, 54), (103, true, 54), (104, true, 27), (107, true, 9), (109, true, 9), (110, true, 9), (113, false, 207), (114, false, 423), (115, true, 261), (121, false, 153), (122, false, 99), (124, false, 153), (125, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse280_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf561 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse280)
    (cert := [(0, true, 120), (1, true, 120), (2, true, 120), (3, true, 120), (5, true, 120), (7, true, 120), (8, true, 120), (9, true, 120), (10, true, 120), (11, true, 120), (12, true, 150), (13, true, 32), (15, true, 32), (16, true, 120), (17, true, 120), (18, true, 30), (19, true, 120), (20, true, 90), (21, true, 60), (22, true, 120), (23, true, 120), (24, true, 30), (25, true, 8), (27, true, 24), (29, true, 32), (34, true, 32), (35, true, 32), (40, true, 150), (41, true, 120), (42, true, 32), (44, true, 32), (45, true, 2980), (46, true, 270), (47, true, 270), (49, true, 270), (52, true, 32), (54, true, 32), (56, true, 32), (58, true, 24), (59, true, 8), (60, true, 270), (62, true, 30), (63, true, 120), (64, true, 120), (65, true, 270), (67, true, 8), (69, true, 24), (70, true, 32), (72, true, 32), (74, true, 32), (78, true, 540), (80, true, 32), (83, true, 540), (87, true, 270), (90, true, 540), (91, true, 270), (94, true, 32), (95, true, 32), (97, true, 8), (99, true, 24), (100, true, 32), (102, true, 32), (105, true, 32), (106, true, 103), (108, true, 120), (109, true, 120), (110, true, 120), (111, true, 120), (115, true, 120), (121, false, 32), (126, false, 150), (127, false, 2980)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse280_subset r hr


end ProofLab.Erdos1011N41
