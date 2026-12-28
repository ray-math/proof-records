import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 2), (3, true, 2), (4, true, 4), (7, true, 4), (8, true, 38), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (17, true, 2), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 2), (22, true, 6), (24, true, 4), (25, true, 2), (26, true, 4), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (34, true, 2), (37, true, 56), (39, true, 2), (41, true, 2), (42, true, 32), (45, true, 6), (47, true, 6), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 4), (55, true, 2), (56, true, 4), (57, true, 2), (58, true, 6), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 12), (70, true, 2), (75, true, 12), (78, true, 6), (80, true, 12), (81, true, 6), (83, true, 2), (84, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (92, true, 2), (93, true, 1), (94, true, 2), (95, true, 2), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 12), (103, false, 56), (105, false, 2), (107, false, 12), (108, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse0)
    (cert := [(3, true, 18), (5, true, 18), (6, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (16, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (23, true, 18), (24, true, 18), (26, true, 18), (28, true, 18), (30, true, 18), (33, true, 18), (35, true, 18), (36, true, 72), (37, true, 18), (38, true, 54), (40, true, 108), (41, true, 18), (43, true, 18), (44, true, 18), (46, true, 18), (48, true, 18), (50, true, 18), (51, true, 18), (53, true, 18), (54, true, 6), (55, true, 12), (56, true, 10), (57, true, 8), (58, true, 18), (59, true, 18), (61, true, 18), (64, true, 18), (65, true, 18), (66, true, 20), (67, true, 14), (68, true, 2), (69, true, 18), (71, true, 2), (72, true, 10), (73, true, 2), (74, true, 2), (75, true, 20), (76, true, 2), (77, true, 20), (79, true, 36), (81, true, 18), (82, true, 18), (85, true, 18), (86, true, 18), (88, true, 18), (90, true, 18), (91, true, 9), (94, true, 18), (97, true, 18), (98, true, 18), (99, true, 18), (100, true, 54), (102, false, 72), (103, false, 18), (106, false, 108), (107, false, 54), (109, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse0_subset r hr


end ProofLab.Erdos1011N41
