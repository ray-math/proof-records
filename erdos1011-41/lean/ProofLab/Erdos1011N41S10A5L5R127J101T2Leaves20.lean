import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse20)
    (cert := [(2, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 44), (16, true, 60), (17, true, 50), (19, true, 16), (21, true, 16), (23, true, 30), (24, true, 60), (25, true, 20), (26, true, 50), (27, true, 60), (28, true, 10), (29, true, 60), (30, true, 40), (31, true, 16), (33, true, 16), (35, true, 16), (38, true, 16), (40, true, 60), (42, true, 16), (43, true, 30), (44, true, 60), (45, true, 20), (46, true, 10), (47, true, 60), (48, true, 40), (50, true, 50), (51, true, 60), (52, true, 4), (53, true, 12), (56, true, 16), (57, true, 16), (59, true, 12), (61, true, 4), (62, true, 1438), (65, true, 110), (66, true, 110), (68, true, 110), (70, true, 16), (73, true, 16), (75, true, 16), (77, true, 16), (79, true, 220), (81, true, 16), (85, true, 220), (87, true, 110), (89, true, 220), (91, true, 110), (92, true, 16), (94, true, 16), (96, true, 8), (97, true, 8), (100, true, 16), (101, true, 16), (104, true, 16), (105, true, 39), (106, true, 60), (109, true, 60), (110, true, 60), (111, true, 60), (118, true, 60), (120, false, 1438)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse20)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 8), (3, true, 10), (8, true, 10), (9, true, 10), (10, true, 2), (11, true, 10), (13, true, 10), (14, true, 10), (18, true, 4), (19, true, 2), (20, true, 2), (22, true, 8), (24, true, 10), (26, true, 10), (30, true, 10), (32, true, 8), (34, true, 8), (35, true, 6), (36, true, 2), (37, true, 8), (39, true, 10), (40, true, 10), (41, true, 70), (42, true, 8), (43, true, 10), (48, true, 10), (49, true, 82), (50, true, 10), (54, true, 8), (55, true, 8), (58, true, 8), (60, true, 8), (63, true, 62), (64, true, 72), (66, true, 10), (67, true, 10), (69, true, 8), (71, true, 6), (72, true, 2), (74, true, 8), (76, true, 8), (78, true, 20), (80, true, 4), (82, true, 4), (83, true, 10), (84, true, 10), (86, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (93, true, 8), (95, true, 8), (98, true, 8), (99, true, 8), (102, true, 8), (103, true, 3), (104, true, 2), (106, true, 10), (107, true, 2), (108, true, 10), (109, true, 10), (110, true, 10), (111, true, 10), (113, false, 10), (114, false, 70), (116, true, 82), (118, true, 10), (120, true, 62), (122, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse20_subset r hr


end ProofLab.Erdos1011N41
