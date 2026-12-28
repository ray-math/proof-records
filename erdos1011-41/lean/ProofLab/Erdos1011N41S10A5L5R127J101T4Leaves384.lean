import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse384

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf768 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse384)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 7), (9, true, 7), (11, true, 5), (12, true, 5), (13, true, 5), (15, true, 7), (16, true, 3), (18, true, 1), (19, true, 3), (20, true, 7), (22, true, 7), (24, true, 10), (25, true, 5), (27, true, 10), (29, true, 70), (30, true, 10), (31, true, 5), (33, true, 3), (34, true, 7), (35, true, 5), (37, true, 5), (39, true, 5), (40, true, 10), (41, true, 70), (42, true, 60), (46, true, 7), (48, true, 7), (49, true, 7), (52, true, 7), (53, true, 5), (55, true, 5), (58, true, 5), (59, true, 2), (60, true, 5), (62, true, 7), (64, true, 1), (65, true, 3), (66, true, 3), (69, true, 7), (70, true, 10), (74, true, 5), (75, true, 7), (77, true, 5), (78, true, 5), (79, true, 5), (82, true, 10), (84, true, 5), (87, true, 7), (89, true, 7), (90, true, 7), (92, true, 2), (93, true, 5), (95, true, 7), (98, true, 2), (99, true, 3), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (106, true, 10), (108, false, 60), (109, true, 10), (110, true, 70), (111, true, 5), (112, true, 5), (114, true, 80), (115, true, 10), (116, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse384_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf769 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse384)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (9, true, 18), (10, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (17, true, 18), (21, true, 18), (23, true, 18), (24, true, 18), (26, true, 144), (28, true, 36), (32, true, 72), (34, true, 18), (36, true, 18), (37, true, 6), (38, true, 12), (40, true, 18), (43, true, 18), (44, true, 18), (45, true, 18), (47, true, 18), (50, true, 18), (51, true, 18), (53, true, 8), (54, true, 10), (55, true, 8), (56, true, 10), (57, true, 18), (61, true, 18), (63, true, 18), (67, true, 18), (68, true, 18), (70, true, 2), (71, true, 12), (72, true, 20), (73, true, 2), (76, true, 18), (77, true, 14), (78, true, 2), (79, true, 20), (80, true, 2), (81, true, 20), (83, true, 36), (85, true, 18), (86, true, 18), (88, true, 18), (91, true, 18), (94, true, 18), (96, true, 18), (97, true, 9), (101, true, 18), (102, true, 18), (103, true, 18), (104, true, 18), (106, true, 18), (108, true, 36), (109, false, 144), (111, false, 36), (112, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse384_subset r hr


end ProofLab.Erdos1011N41
