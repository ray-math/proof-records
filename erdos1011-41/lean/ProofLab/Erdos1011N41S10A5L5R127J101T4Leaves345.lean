import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse345

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf690 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse345)
    (cert := [(2, true, 18), (4, true, 18), (7, true, 18), (9, true, 18), (12, true, 18), (13, true, 18), (14, true, 36), (15, true, 54), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 28), (20, true, 26), (21, true, 32), (22, true, 22), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 54), (28, true, 54), (30, true, 54), (32, true, 18), (33, true, 18), (34, true, 18), (36, true, 522), (37, true, 234), (39, true, 198), (40, true, 54), (41, true, 234), (42, true, 12), (43, true, 40), (44, true, 2), (45, true, 8), (46, true, 26), (47, true, 20), (49, true, 54), (50, true, 54), (52, true, 54), (53, true, 54), (54, true, 54), (56, true, 18), (57, true, 252), (59, true, 14), (60, true, 40), (61, true, 40), (62, true, 14), (64, true, 54), (65, true, 54), (67, true, 54), (68, true, 54), (69, true, 54), (73, true, 108), (74, true, 54), (78, true, 108), (79, true, 22), (80, true, 40), (81, true, 36), (82, true, 108), (85, true, 18), (86, true, 36), (87, true, 54), (88, true, 54), (90, true, 36), (91, true, 18), (92, true, 54), (93, true, 54), (94, true, 27), (96, true, 18), (97, true, 18), (99, true, 18), (100, true, 18), (105, false, 522), (106, false, 198), (108, false, 234), (109, true, 270), (110, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse345_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf691 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse345)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (5, true, 8), (6, true, 6), (8, true, 14), (9, true, 6), (10, true, 6), (11, true, 14), (12, true, 6), (13, true, 6), (15, true, 6), (18, true, 6), (20, true, 6), (21, true, 6), (25, true, 6), (27, true, 6), (29, true, 6), (31, true, 6), (34, true, 6), (35, true, 6), (36, true, 58), (38, true, 6), (39, true, 42), (40, true, 6), (42, true, 6), (47, true, 6), (48, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (55, true, 6), (56, true, 6), (58, true, 14), (59, true, 6), (61, true, 6), (63, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 8), (71, true, 2), (72, true, 2), (74, true, 6), (75, true, 2), (76, true, 8), (77, true, 2), (79, true, 8), (83, true, 4), (84, true, 8), (85, true, 6), (87, true, 6), (89, true, 6), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 3), (95, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (102, true, 6), (105, false, 58), (106, false, 42), (109, true, 20), (110, true, 6), (111, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse345_subset r hr


end ProofLab.Erdos1011N41
