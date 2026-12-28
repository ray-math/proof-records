import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse28)
    (cert := [(2, true, 18), (5, true, 18), (7, true, 18), (10, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (16, true, 18), (19, true, 18), (20, true, 12), (21, true, 6), (22, true, 18), (24, true, 18), (27, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 18), (35, true, 18), (36, true, 54), (37, true, 90), (38, true, 54), (40, true, 18), (41, true, 36), (42, true, 18), (44, true, 18), (45, true, 8), (46, true, 10), (48, true, 18), (50, true, 18), (52, true, 18), (54, true, 18), (55, true, 18), (58, true, 2), (59, true, 16), (60, true, 8), (61, true, 10), (62, true, 18), (64, true, 18), (67, true, 18), (68, true, 18), (71, true, 18), (72, true, 20), (73, true, 2), (74, true, 14), (75, true, 18), (77, true, 12), (78, true, 20), (79, true, 4), (80, true, 2), (81, true, 20), (83, true, 36), (85, true, 18), (86, true, 18), (88, true, 18), (89, true, 18), (91, true, 18), (92, true, 18), (93, true, 9), (96, true, 18), (97, true, 18), (99, true, 18), (100, true, 18), (101, true, 54), (103, false, 54), (104, false, 90), (105, false, 18), (107, false, 36), (110, false, 54), (111, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse28_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse28)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (8, true, 6), (9, true, 36), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 6), (20, true, 6), (23, true, 6), (25, true, 4), (26, true, 4), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (33, true, 4), (34, true, 2), (35, true, 2), (37, true, 52), (39, true, 6), (40, true, 26), (42, true, 4), (43, true, 30), (47, true, 6), (49, true, 6), (51, true, 4), (52, true, 4), (53, true, 4), (56, true, 4), (57, true, 6), (60, true, 6), (63, true, 6), (65, true, 4), (66, true, 2), (67, true, 2), (69, true, 4), (70, true, 4), (72, true, 12), (76, true, 4), (78, true, 12), (82, true, 6), (84, true, 12), (85, true, 6), (87, true, 4), (88, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 1), (94, true, 2), (95, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 24), (104, false, 52), (105, false, 26), (110, false, 24), (111, true, 6), (112, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse28_subset r hr


end ProofLab.Erdos1011N41
