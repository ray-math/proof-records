import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse27)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 6), (10, true, 6), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 6), (25, true, 14), (26, true, 14), (27, true, 42), (28, true, 14), (29, true, 14), (30, true, 6), (32, true, 14), (33, true, 14), (36, true, 28), (40, true, 6), (42, true, 6), (43, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 14), (52, true, 14), (55, true, 14), (57, true, 6), (60, true, 6), (63, true, 6), (64, true, 6), (67, true, 14), (68, true, 14), (69, true, 6), (71, true, 28), (72, true, 14), (73, true, 28), (76, true, 6), (79, true, 6), (80, true, 4), (81, true, 2), (83, true, 6), (86, true, 6), (88, true, 6), (89, true, 1), (92, true, 14), (93, true, 14), (94, true, 14), (95, true, 14), (96, true, 14), (100, true, 14), (101, true, 14), (103, false, 14), (107, true, 28), (108, true, 42), (109, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse27_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse27)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (7, true, 16), (8, true, 42), (9, true, 16), (11, true, 21), (12, true, 21), (13, true, 21), (15, true, 16), (16, true, 8), (19, true, 8), (21, true, 16), (23, true, 12), (24, true, 4), (25, true, 42), (26, true, 42), (28, true, 42), (29, true, 42), (30, true, 16), (31, true, 21), (34, true, 21), (35, true, 42), (37, true, 21), (38, true, 2), (39, true, 14), (41, true, 16), (44, true, 16), (45, true, 16), (50, true, 21), (51, true, 21), (53, true, 42), (54, true, 42), (56, true, 21), (58, true, 16), (59, true, 6), (60, true, 10), (61, true, 10), (62, true, 6), (65, true, 16), (66, true, 21), (67, true, 42), (69, true, 16), (70, true, 21), (71, true, 42), (74, true, 42), (75, true, 21), (77, true, 16), (78, true, 16), (82, true, 16), (84, true, 16), (85, true, 10), (86, true, 2), (87, true, 4), (90, true, 16), (91, true, 5), (92, true, 42), (93, true, 42), (94, true, 42), (95, true, 42), (96, true, 42), (97, true, 42), (100, true, 42), (101, true, 42), (105, true, 42), (106, true, 84), (107, true, 84), (110, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse27_subset r hr


end ProofLab.Erdos1011N41
