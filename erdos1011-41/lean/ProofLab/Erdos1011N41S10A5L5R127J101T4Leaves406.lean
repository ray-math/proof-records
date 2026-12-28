import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse406

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf812 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse406)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 6), (11, true, 8), (13, true, 10), (14, true, 4), (17, true, 11), (18, true, 11), (20, true, 11), (22, true, 14), (24, true, 14), (25, true, 8), (26, true, 6), (28, true, 2), (29, true, 12), (32, true, 118), (33, true, 22), (34, true, 22), (36, true, 22), (37, true, 14), (38, true, 22), (39, true, 22), (40, true, 11), (42, true, 11), (43, true, 11), (45, true, 14), (46, true, 14), (48, true, 14), (49, true, 14), (50, true, 22), (52, true, 11), (53, true, 11), (55, true, 11), (57, true, 14), (58, true, 14), (59, true, 12), (60, true, 2), (62, true, 14), (63, true, 22), (64, true, 22), (65, true, 11), (66, true, 11), (67, true, 11), (68, true, 14), (70, true, 11), (71, true, 22), (72, true, 11), (74, true, 22), (75, true, 14), (77, true, 14), (79, true, 8), (80, true, 6), (81, true, 14), (83, true, 14), (86, true, 3), (87, true, 8), (89, true, 22), (90, true, 22), (92, true, 22), (96, true, 22), (97, false, 118), (101, true, 22), (107, true, 44), (108, true, 22), (110, true, 22), (112, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse406_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf813 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse406)
    (cert := [(0, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (8, true, 22), (9, true, 22), (10, true, 14), (12, true, 4), (13, true, 12), (15, true, 6), (16, true, 11), (19, true, 11), (20, true, 11), (21, true, 10), (22, true, 8), (23, true, 12), (24, true, 6), (27, true, 18), (29, true, 10), (30, true, 8), (31, true, 22), (32, true, 158), (33, true, 22), (34, true, 22), (35, true, 22), (37, true, 18), (41, true, 11), (42, true, 11), (44, true, 11), (45, true, 18), (46, true, 18), (47, true, 4), (48, true, 14), (49, true, 18), (50, true, 22), (51, true, 11), (54, true, 11), (56, true, 22), (57, true, 18), (58, true, 18), (61, true, 18), (62, true, 18), (63, true, 22), (64, true, 11), (65, true, 11), (66, true, 11), (67, true, 11), (68, true, 18), (69, true, 11), (70, true, 11), (71, true, 11), (72, true, 22), (73, true, 11), (76, true, 18), (77, true, 18), (78, true, 18), (81, true, 18), (82, true, 4), (84, true, 10), (85, true, 4), (86, true, 7), (87, true, 4), (88, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (95, true, 22), (96, true, 22), (97, false, 158), (101, true, 22), (105, true, 11), (107, true, 33), (108, true, 22), (109, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse406_subset r hr


end ProofLab.Erdos1011N41
