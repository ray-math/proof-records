import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse192

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf384 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse192)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (5, true, 3), (6, true, 10), (7, true, 10), (8, true, 7), (9, true, 10), (10, true, 10), (11, true, 10), (17, true, 3), (19, true, 3), (21, true, 10), (25, true, 10), (26, true, 10), (29, true, 3), (31, true, 3), (32, true, 3), (34, true, 1), (36, true, 2), (38, true, 10), (39, true, 77), (40, true, 10), (44, true, 3), (45, true, 57), (46, true, 67), (52, true, 10), (53, true, 10), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 10), (60, true, 10), (63, true, 10), (65, true, 3), (67, true, 3), (69, true, 3), (71, true, 3), (73, true, 20), (76, true, 3), (77, true, 10), (79, true, 10), (81, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (89, true, 3), (91, true, 2), (92, true, 1), (93, true, 1), (94, true, 2), (96, true, 2), (97, true, 1), (98, true, 3), (101, true, 3), (102, true, 2), (103, true, 10), (104, true, 10), (105, true, 10), (106, true, 7), (107, true, 10), (108, true, 10), (109, true, 10), (110, true, 77), (111, true, 10), (112, false, 77), (114, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse192_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf385 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse192)
    (cert := [(0, true, 21), (2, true, 21), (3, true, 71), (4, true, 21), (9, true, 21), (10, true, 21), (11, true, 21), (12, true, 18), (13, true, 68), (14, true, 3), (15, true, 21), (16, true, 3), (18, true, 3), (20, true, 21), (22, true, 3), (23, true, 21), (24, true, 24), (26, true, 21), (27, true, 3), (28, true, 9), (29, true, 15), (30, true, 3), (31, true, 21), (32, true, 9), (33, true, 15), (35, true, 3), (37, true, 21), (38, true, 21), (40, true, 21), (41, true, 146), (42, true, 99), (43, true, 195), (44, true, 24), (47, true, 21), (48, true, 71), (49, true, 21), (50, true, 21), (51, true, 3), (53, true, 24), (54, true, 24), (55, true, 24), (56, true, 24), (57, true, 24), (59, true, 24), (61, true, 24), (62, true, 50), (64, true, 24), (66, true, 24), (68, true, 24), (70, true, 24), (72, true, 24), (74, true, 48), (75, true, 21), (76, true, 3), (78, true, 29), (80, true, 19), (82, true, 20), (83, true, 4), (84, true, 48), (87, true, 21), (88, true, 3), (90, true, 24), (92, true, 24), (95, true, 24), (97, true, 24), (99, true, 24), (100, true, 12), (103, true, 21), (106, true, 21), (107, true, 21), (108, true, 21), (109, true, 21), (111, true, 21), (112, true, 89), (113, false, 146), (114, false, 50), (116, false, 99), (117, false, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse192_subset r hr


end ProofLab.Erdos1011N41
