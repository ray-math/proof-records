import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse320

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf640 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse320)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (13, true, 18), (16, true, 18), (17, true, 22), (21, true, 22), (23, true, 22), (27, true, 18), (28, true, 18), (30, true, 4), (31, true, 4), (32, true, 6), (33, true, 4), (34, true, 4), (35, true, 14), (37, true, 158), (38, true, 22), (39, true, 66), (41, true, 22), (42, true, 18), (44, true, 22), (46, true, 22), (48, true, 44), (51, true, 18), (53, true, 18), (56, true, 18), (58, true, 18), (60, true, 22), (62, true, 22), (63, true, 22), (65, true, 18), (67, true, 18), (69, true, 18), (72, true, 2), (73, true, 4), (74, true, 12), (75, true, 44), (77, true, 18), (79, true, 22), (80, true, 22), (82, true, 22), (84, true, 44), (86, true, 22), (87, true, 18), (89, true, 4), (91, true, 14), (93, true, 18), (94, true, 18), (96, true, 8), (98, true, 10), (99, true, 7), (100, true, 4), (103, true, 22), (104, true, 22), (105, true, 22), (106, true, 22), (108, false, 158), (109, true, 22), (110, true, 22), (113, true, 66), (114, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse320_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf641 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse320)
    (cert := [(3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 50), (14, true, 12), (15, true, 12), (17, true, 40), (18, true, 40), (19, true, 10), (20, true, 30), (21, true, 40), (22, true, 20), (23, true, 40), (24, true, 40), (25, true, 10), (26, true, 8), (27, true, 4), (29, true, 12), (30, true, 12), (36, true, 12), (37, true, 12), (38, true, 40), (40, true, 50), (41, true, 40), (42, true, 12), (43, true, 90), (45, true, 10), (46, true, 40), (47, true, 40), (49, true, 90), (50, true, 4), (52, true, 8), (54, true, 12), (55, true, 12), (57, true, 8), (58, true, 4), (59, true, 940), (61, true, 90), (62, true, 90), (64, true, 90), (66, true, 12), (68, true, 12), (70, true, 12), (71, true, 12), (76, true, 180), (78, true, 12), (81, true, 180), (83, true, 90), (85, true, 180), (86, true, 90), (88, true, 12), (90, true, 12), (92, true, 12), (95, true, 12), (96, true, 8), (97, true, 4), (100, true, 12), (101, true, 33), (102, true, 40), (104, true, 40), (105, true, 40), (106, true, 40), (108, false, 12), (109, true, 40), (110, true, 40), (111, false, 50), (115, false, 940)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse320_subset r hr


end ProofLab.Erdos1011N41
