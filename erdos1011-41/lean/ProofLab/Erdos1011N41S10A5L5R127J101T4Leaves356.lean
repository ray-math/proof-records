import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse356

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf712 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse356)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (25, true, 2), (28, true, 2), (30, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 12), (42, true, 2), (43, true, 20), (44, true, 8), (45, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (54, true, 2), (56, true, 2), (58, true, 2), (60, true, 2), (62, true, 2), (65, true, 2), (69, true, 2), (71, true, 2), (73, true, 2), (75, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (84, true, 4), (86, true, 2), (88, true, 2), (89, true, 2), (92, true, 2), (94, true, 2), (96, true, 2), (98, true, 2), (100, true, 2), (101, true, 1), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (111, true, 2), (114, true, 2), (115, false, 20), (116, false, 8), (117, false, 2), (120, false, 2), (122, true, 2), (123, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse356_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf713 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse356)
    (cert := [(1, true, 60), (2, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (11, true, 60), (12, true, 60), (15, true, 60), (16, true, 60), (17, true, 50), (18, true, 18), (20, true, 12), (21, true, 6), (22, true, 60), (23, true, 30), (24, true, 20), (25, true, 60), (26, true, 50), (27, true, 60), (28, true, 10), (29, true, 40), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 18), (35, true, 18), (37, true, 18), (38, true, 60), (40, true, 60), (44, true, 18), (46, true, 18), (47, true, 1160), (48, true, 110), (50, true, 110), (52, true, 110), (53, true, 18), (55, true, 18), (57, true, 18), (59, true, 18), (61, true, 30), (62, true, 60), (63, true, 20), (64, true, 10), (65, true, 60), (66, true, 40), (67, true, 50), (68, true, 60), (70, true, 18), (72, true, 18), (74, true, 18), (76, true, 12), (77, true, 6), (81, true, 220), (83, true, 18), (85, true, 220), (87, true, 110), (90, true, 220), (91, true, 18), (93, true, 18), (95, true, 18), (97, true, 18), (99, true, 18), (102, true, 18), (103, true, 37), (104, true, 60), (107, true, 60), (108, true, 60), (109, true, 60), (111, true, 60), (114, true, 60), (116, false, 18), (120, false, 110), (124, false, 1160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse356_subset r hr


end ProofLab.Erdos1011N41
