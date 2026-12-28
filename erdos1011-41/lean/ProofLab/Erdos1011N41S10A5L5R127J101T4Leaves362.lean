import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse362

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf724 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse362)
    (cert := [(0, true, 11), (1, true, 11), (2, true, 11), (3, true, 11), (4, true, 11), (6, true, 11), (7, true, 11), (8, true, 11), (10, true, 11), (11, true, 21), (12, true, 11), (14, true, 9), (15, true, 1), (16, true, 11), (17, true, 11), (19, true, 11), (21, true, 11), (22, true, 11), (23, true, 11), (25, true, 21), (27, true, 21), (30, true, 21), (32, true, 8), (33, true, 11), (34, true, 2), (36, true, 147), (37, true, 18), (38, true, 88), (39, true, 199), (40, true, 11), (41, true, 21), (43, true, 136), (44, true, 22), (45, true, 7), (46, true, 22), (47, true, 22), (50, true, 21), (51, true, 21), (54, true, 21), (57, true, 21), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 11), (65, true, 22), (68, true, 21), (69, true, 11), (70, true, 10), (73, true, 21), (74, true, 21), (76, true, 44), (77, true, 21), (79, true, 44), (80, true, 22), (81, true, 44), (83, true, 11), (84, true, 11), (87, true, 21), (90, true, 21), (91, true, 21), (93, true, 10), (94, true, 11), (95, true, 21), (97, true, 10), (98, true, 1), (100, true, 11), (102, true, 11), (103, true, 11), (105, true, 147), (108, true, 18), (109, false, 199), (110, true, 11), (113, false, 136), (115, false, 7), (117, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse362_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf725 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse362)
    (cert := [(0, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 50), (11, true, 21), (13, true, 3), (15, true, 18), (16, true, 60), (17, true, 10), (18, true, 40), (19, true, 60), (20, true, 50), (22, true, 60), (23, true, 30), (24, true, 20), (26, true, 21), (28, true, 15), (29, true, 6), (31, true, 21), (35, true, 21), (36, true, 60), (37, true, 60), (39, true, 21), (40, true, 60), (41, true, 21), (42, true, 1150), (44, true, 110), (46, true, 110), (48, true, 110), (49, true, 21), (52, true, 21), (53, true, 18), (55, true, 3), (56, true, 21), (58, true, 50), (59, true, 60), (61, true, 10), (62, true, 60), (63, true, 40), (64, true, 30), (65, true, 60), (66, true, 20), (67, true, 21), (69, true, 21), (71, true, 3), (72, true, 18), (75, true, 21), (76, true, 220), (78, true, 21), (79, true, 220), (80, true, 110), (82, true, 220), (83, true, 60), (85, true, 50), (86, true, 21), (88, true, 12), (89, true, 9), (92, true, 21), (93, true, 6), (94, true, 15), (96, true, 21), (98, true, 21), (99, true, 34), (100, true, 60), (101, true, 60), (103, true, 60), (105, true, 60), (108, true, 60), (109, false, 21), (110, true, 60), (120, false, 1150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse362_subset r hr


end ProofLab.Erdos1011N41
