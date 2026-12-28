import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse3)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (9, true, 3), (10, true, 3), (14, true, 3), (15, true, 1), (17, true, 3), (18, true, 1), (19, true, 3), (20, true, 6), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 3), (35, true, 1), (36, true, 3), (37, true, 5), (38, true, 5), (39, true, 24), (40, true, 29), (41, true, 9), (43, true, 4), (44, true, 3), (46, true, 6), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 15), (53, true, 6), (54, true, 4), (57, true, 4), (59, true, 4), (60, true, 4), (61, true, 18), (64, true, 6), (65, true, 6), (66, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (72, true, 9), (73, true, 3), (75, true, 4), (77, true, 12), (78, true, 6), (80, true, 12), (81, true, 3), (82, true, 3), (83, true, 4), (85, true, 4), (86, true, 4), (88, true, 4), (89, true, 4), (90, true, 1), (91, true, 2), (93, true, 3), (95, true, 3), (96, true, 3), (97, true, 3), (98, false, 5), (99, false, 5), (100, false, 29), (101, true, 3), (102, true, 18), (103, false, 24), (107, false, 9), (109, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse3)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 5), (4, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (10, true, 4), (11, true, 5), (12, true, 1), (13, true, 1), (14, true, 5), (15, true, 1), (16, true, 1), (17, true, 2), (19, true, 4), (20, true, 5), (21, true, 5), (22, true, 10), (24, true, 5), (25, true, 5), (28, true, 4), (29, true, 1), (32, true, 3), (33, true, 4), (35, true, 4), (37, true, 19), (38, true, 11), (39, true, 46), (40, true, 11), (42, true, 4), (44, true, 5), (45, true, 5), (46, true, 5), (48, true, 10), (51, true, 5), (52, true, 46), (53, true, 10), (55, true, 4), (56, true, 4), (58, true, 4), (60, true, 4), (62, true, 36), (63, true, 51), (65, true, 10), (66, true, 4), (67, true, 4), (69, true, 4), (71, true, 4), (73, true, 20), (74, true, 4), (76, true, 20), (79, true, 10), (80, true, 20), (82, true, 10), (83, true, 4), (84, true, 4), (86, true, 4), (87, true, 4), (89, true, 4), (91, true, 4), (92, true, 1), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 5), (97, true, 5), (98, false, 19), (99, false, 11), (100, false, 11), (101, true, 5), (102, true, 51), (103, false, 46), (109, true, 26), (110, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
