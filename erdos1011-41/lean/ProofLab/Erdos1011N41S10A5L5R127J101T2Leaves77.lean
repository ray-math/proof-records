import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse77

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf154 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse77)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (27, true, 2), (29, true, 6), (30, true, 18), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 10), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 10), (70, true, 4), (72, true, 2), (74, true, 4), (76, true, 2), (79, true, 4), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (88, true, 1), (89, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, false, 6), (96, false, 18), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 16), (101, true, 2), (102, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse77_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf155 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse77)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 10), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (29, true, 16), (30, true, 8), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (41, true, 8), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 10), (57, true, 10), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (67, true, 10), (68, true, 2), (69, true, 4), (71, true, 2), (73, true, 4), (75, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 1), (89, true, 2), (90, true, 2), (91, true, 2), (93, true, 2), (94, true, 2), (95, false, 16), (96, false, 8), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 22), (102, true, 12), (103, false, 2), (104, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse77_subset r hr


end ProofLab.Erdos1011N41
