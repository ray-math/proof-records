import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse21)
    (cert := [(1, true, 30), (2, true, 30), (3, true, 134), (4, true, 30), (5, true, 18), (6, true, 12), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 8), (13, true, 8), (16, true, 30), (18, true, 30), (20, true, 30), (21, true, 8), (23, true, 8), (27, true, 8), (31, true, 8), (32, true, 30), (33, true, 30), (35, true, 30), (37, true, 8), (38, true, 30), (39, true, 30), (40, true, 30), (41, true, 104), (42, true, 30), (43, true, 104), (44, true, 30), (45, true, 30), (46, true, 2), (48, true, 6), (49, true, 8), (51, true, 8), (53, true, 6), (54, true, 2), (57, true, 30), (58, true, 14), (59, true, 16), (60, true, 104), (62, true, 30), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 2), (67, true, 6), (69, true, 32), (72, true, 28), (73, true, 8), (76, true, 60), (82, true, 30), (83, true, 30), (84, true, 30), (86, true, 8), (89, true, 8), (90, true, 4), (91, true, 4), (93, true, 8), (95, true, 8), (98, true, 8), (99, true, 7), (100, true, 30), (101, true, 30), (102, true, 12), (103, true, 30), (104, true, 30), (105, true, 30), (108, true, 30), (109, true, 30), (110, true, 30), (111, false, 30), (113, true, 298), (114, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse21)
    (cert := [(0, true, 198), (2, true, 198), (4, true, 198), (5, true, 198), (9, true, 198), (10, true, 198), (12, true, 144), (14, true, 144), (15, true, 198), (17, true, 198), (19, true, 198), (22, true, 144), (24, true, 54), (25, true, 36), (26, true, 54), (27, true, 90), (28, true, 54), (29, true, 90), (30, true, 54), (32, true, 198), (33, true, 198), (34, true, 396), (35, true, 198), (36, true, 1242), (37, true, 144), (38, true, 198), (39, true, 198), (45, true, 198), (46, true, 108), (47, true, 36), (50, true, 144), (52, true, 144), (55, true, 144), (56, true, 198), (58, true, 198), (61, true, 198), (63, true, 144), (64, true, 144), (65, true, 144), (67, true, 144), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 220), (72, true, 110), (74, true, 144), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 220), (79, true, 110), (80, true, 22), (81, true, 220), (84, true, 396), (85, true, 144), (87, true, 72), (88, true, 18), (89, true, 54), (92, true, 144), (94, true, 144), (96, true, 144), (97, true, 45), (98, true, 54), (100, true, 198), (103, true, 198), (104, true, 198), (105, true, 198), (108, true, 198), (109, true, 198), (110, true, 198), (111, false, 198), (116, false, 396), (118, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse21_subset r hr


end ProofLab.Erdos1011N41
