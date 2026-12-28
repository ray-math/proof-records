import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse12)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (10, true, 1), (11, true, 3), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 4), (23, true, 4), (25, true, 4), (28, true, 4), (30, true, 4), (32, true, 4), (34, true, 4), (41, true, 6), (42, true, 11), (43, true, 2), (44, true, 39), (45, true, 4), (46, true, 54), (47, true, 1), (48, true, 3), (49, true, 1), (51, true, 3), (54, true, 1), (55, true, 3), (57, true, 4), (59, true, 4), (61, true, 4), (62, true, 4), (63, true, 49), (64, true, 1), (65, true, 3), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 1), (70, true, 3), (72, true, 4), (73, true, 4), (74, true, 4), (77, true, 4), (78, true, 56), (79, true, 8), (81, true, 4), (82, true, 8), (84, true, 4), (86, true, 8), (88, true, 3), (89, true, 1), (90, true, 4), (91, true, 4), (92, true, 3), (93, true, 1), (94, true, 4), (95, true, 4), (97, true, 2), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, false, 6), (105, false, 11), (106, false, 39), (107, true, 54), (110, false, 2), (111, false, 56), (114, true, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse12)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 6), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 4), (16, true, 4), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 2), (27, true, 2), (29, true, 4), (31, true, 4), (33, true, 4), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 116), (41, true, 12), (42, true, 16), (44, true, 8), (45, true, 4), (46, true, 116), (48, true, 10), (50, true, 10), (52, true, 10), (53, true, 10), (55, true, 10), (56, true, 4), (58, true, 4), (60, true, 4), (62, true, 4), (65, true, 10), (68, true, 10), (70, true, 10), (71, true, 4), (73, true, 4), (74, true, 2), (75, true, 2), (76, true, 4), (78, true, 106), (80, true, 20), (81, true, 4), (83, true, 20), (85, true, 10), (87, true, 20), (88, true, 10), (90, true, 4), (91, true, 4), (93, true, 4), (94, true, 4), (96, true, 4), (98, true, 4), (99, true, 1), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, false, 12), (105, false, 16), (106, false, 8), (107, true, 116), (108, true, 20), (111, false, 106), (112, true, 166)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
