import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse391

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf782 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse391)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 5), (3, true, 15), (4, true, 5), (7, true, 20), (9, true, 15), (10, true, 20), (11, true, 20), (12, true, 20), (14, true, 5), (15, true, 5), (17, true, 5), (18, true, 15), (19, true, 20), (22, true, 20), (24, true, 5), (26, true, 5), (28, true, 5), (30, true, 5), (32, true, 20), (33, true, 95), (35, true, 20), (36, true, 5), (39, true, 20), (40, true, 20), (43, true, 20), (44, true, 20), (46, true, 20), (47, true, 20), (48, true, 5), (50, true, 5), (52, true, 5), (53, true, 5), (56, true, 20), (57, true, 4), (58, true, 16), (59, true, 20), (63, true, 5), (65, true, 5), (67, true, 5), (70, true, 5), (71, true, 40), (75, true, 5), (77, true, 20), (78, true, 16), (79, true, 4), (80, true, 20), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 24), (85, true, 4), (86, true, 8), (87, true, 20), (89, true, 5), (90, true, 5), (93, true, 5), (94, true, 5), (96, true, 5), (97, true, 5), (98, true, 5), (101, true, 20), (102, true, 15), (103, true, 20), (104, true, 20), (105, true, 20), (107, true, 20), (109, true, 40), (110, true, 20), (113, true, 20), (116, false, 95)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse391_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf783 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse391)
    (cert := [(0, true, 11), (2, true, 22), (3, true, 11), (5, true, 11), (6, true, 11), (7, true, 22), (8, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 12), (16, true, 12), (18, true, 11), (20, true, 11), (21, true, 11), (23, true, 12), (25, true, 12), (27, true, 12), (29, true, 4), (31, true, 8), (32, true, 142), (34, true, 22), (35, true, 22), (36, true, 12), (37, true, 120), (38, true, 11), (40, true, 22), (41, true, 142), (42, true, 11), (45, true, 11), (46, true, 22), (47, true, 22), (48, true, 12), (49, true, 12), (51, true, 12), (53, true, 2), (54, true, 10), (55, true, 11), (57, true, 11), (60, true, 11), (61, true, 8), (62, true, 4), (64, true, 12), (66, true, 2), (67, true, 10), (68, true, 2), (69, true, 10), (72, true, 11), (73, true, 22), (74, true, 12), (76, true, 11), (77, true, 11), (79, true, 11), (82, true, 11), (83, true, 22), (88, true, 12), (91, true, 12), (92, true, 12), (94, true, 12), (95, true, 12), (99, true, 1), (100, true, 10), (101, true, 22), (103, true, 22), (104, true, 22), (105, true, 22), (107, true, 142), (109, true, 44), (110, true, 22), (113, true, 164), (116, true, 22), (117, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse391_subset r hr


end ProofLab.Erdos1011N41
