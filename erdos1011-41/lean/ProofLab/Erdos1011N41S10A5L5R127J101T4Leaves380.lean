import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse380

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf760 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1012, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1012, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse380)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (12, true, 7), (13, true, 7), (15, true, 5), (17, true, 5), (21, true, 5), (22, true, 7), (24, true, 2), (25, true, 2), (26, true, 3), (28, true, 7), (29, true, 7), (30, true, 10), (32, true, 3), (34, true, 70), (38, true, 10), (39, true, 10), (40, true, 7), (42, true, 5), (44, true, 5), (47, true, 5), (48, true, 60), (49, true, 7), (50, true, 4), (51, true, 3), (52, true, 7), (53, true, 7), (55, true, 5), (58, true, 5), (61, true, 5), (62, true, 4), (63, true, 3), (65, true, 7), (66, true, 4), (68, true, 3), (70, true, 7), (72, true, 10), (73, true, 5), (75, true, 3), (76, true, 4), (77, true, 5), (78, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 5), (86, true, 65), (87, true, 5), (89, true, 7), (90, true, 7), (91, true, 7), (93, true, 7), (94, true, 7), (97, true, 2), (98, true, 3), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (106, true, 10), (108, false, 60), (109, true, 3), (110, true, 70), (113, true, 20), (114, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse380_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf761 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse380)
    (cert := [(1, true, 55), (2, true, 55), (3, true, 55), (4, true, 55), (6, true, 55), (8, true, 55), (9, true, 7), (10, true, 41), (11, true, 7), (12, true, 40), (13, true, 40), (14, true, 21), (16, true, 41), (17, true, 48), (18, true, 14), (19, true, 48), (20, true, 14), (22, true, 40), (23, true, 10), (27, true, 30), (28, true, 40), (29, true, 40), (30, true, 55), (31, true, 55), (32, true, 55), (33, true, 255), (35, true, 55), (36, true, 55), (37, true, 400), (41, true, 40), (43, true, 62), (45, true, 62), (46, true, 62), (48, true, 345), (49, true, 40), (50, true, 25), (51, true, 15), (52, true, 40), (53, true, 40), (54, true, 55), (56, true, 7), (57, true, 14), (59, true, 48), (60, true, 62), (62, true, 40), (64, true, 40), (66, true, 15), (67, true, 15), (69, true, 10), (70, true, 15), (71, true, 25), (74, true, 124), (75, true, 10), (76, true, 30), (79, true, 124), (80, true, 34), (81, true, 28), (84, true, 124), (88, true, 62), (89, true, 40), (90, true, 40), (91, true, 35), (92, true, 5), (93, true, 40), (94, true, 40), (95, true, 9), (96, true, 22), (99, true, 55), (101, true, 55), (102, true, 55), (103, true, 55), (104, true, 55), (106, true, 55), (108, false, 345), (109, true, 55), (111, true, 55), (112, true, 510), (113, false, 255)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse380_subset r hr


end ProofLab.Erdos1011N41
