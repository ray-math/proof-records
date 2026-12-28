import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse288

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf576 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse288)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 12), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (30, true, 22), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 12), (36, true, 2), (37, true, 10), (41, true, 2), (43, true, 10), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 1), (84, true, 2), (85, true, 2), (87, true, 2), (90, false, 22), (91, false, 2), (92, true, 4), (98, false, 12), (99, true, 2), (100, false, 2), (101, true, 2), (103, true, 8), (105, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse288_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf577 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse288)
    (cert := [(0, true, 2), (1, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (12, true, 12), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 18), (31, true, 12), (34, true, 6), (35, true, 2), (38, true, 2), (39, true, 10), (40, true, 10), (42, true, 2), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 4), (72, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (90, false, 18), (91, false, 12), (98, false, 6), (99, true, 6), (100, false, 2), (105, true, 10), (106, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse288_subset r hr


end ProofLab.Erdos1011N41
