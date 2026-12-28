import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse374

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf748 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse374)
    (cert := [(2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (9, true, 16), (10, true, 16), (12, true, 16), (15, true, 16), (17, true, 11), (18, true, 11), (20, true, 5), (21, true, 6), (23, true, 16), (26, true, 16), (27, true, 16), (30, true, 16), (32, true, 16), (33, true, 16), (34, true, 16), (36, true, 16), (37, true, 16), (38, true, 16), (39, true, 64), (40, true, 144), (42, true, 16), (43, true, 8), (44, true, 3), (46, true, 11), (47, true, 11), (48, true, 48), (50, true, 16), (52, true, 16), (55, true, 16), (57, true, 16), (58, true, 11), (60, true, 11), (62, true, 10), (63, true, 1), (64, true, 16), (67, true, 16), (69, true, 16), (72, true, 16), (73, true, 8), (74, true, 5), (76, true, 5), (78, true, 9), (79, true, 16), (80, true, 4), (82, true, 23), (83, true, 1), (84, true, 5), (87, true, 27), (90, true, 6), (91, true, 16), (94, true, 16), (97, true, 16), (99, true, 16), (101, true, 16), (102, true, 3), (105, true, 5), (106, true, 16), (107, true, 16), (108, true, 16), (109, true, 16), (111, true, 16), (113, false, 48), (114, true, 16), (115, true, 64), (116, true, 16), (119, false, 144), (121, true, 16), (122, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse374_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf749 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse374)
    (cert := [(0, true, 180), (1, true, 180), (2, true, 180), (5, true, 180), (6, true, 180), (7, true, 63), (8, true, 117), (9, true, 180), (10, true, 180), (11, true, 45), (13, true, 18), (14, true, 63), (16, true, 180), (18, true, 117), (19, true, 63), (20, true, 20), (21, true, 20), (22, true, 140), (24, true, 63), (25, true, 63), (28, true, 63), (29, true, 54), (31, true, 9), (32, true, 180), (34, true, 180), (35, true, 720), (39, true, 180), (41, true, 117), (42, true, 63), (43, true, 180), (45, true, 180), (47, true, 180), (49, true, 63), (51, true, 63), (53, true, 9), (54, true, 54), (56, true, 63), (58, true, 20), (59, true, 160), (61, true, 180), (62, true, 180), (64, true, 63), (65, true, 18), (66, true, 45), (68, true, 63), (70, true, 54), (71, true, 9), (73, true, 20), (75, true, 200), (76, true, 60), (77, true, 40), (78, true, 40), (79, true, 63), (81, true, 360), (85, true, 180), (86, true, 200), (87, true, 160), (88, true, 20), (89, true, 200), (92, true, 63), (93, true, 63), (95, true, 36), (96, true, 27), (98, true, 63), (100, true, 63), (103, true, 63), (104, true, 27), (106, true, 180), (107, true, 180), (108, true, 180), (109, true, 180), (111, true, 180), (114, true, 180), (115, true, 180), (119, true, 117), (120, false, 720)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse374_subset r hr


end ProofLab.Erdos1011N41
