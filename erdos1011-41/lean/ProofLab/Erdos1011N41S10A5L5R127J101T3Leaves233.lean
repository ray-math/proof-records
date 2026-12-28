import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse233

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf466 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse233)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (13, true, 22), (14, true, 22), (15, true, 12), (17, true, 4), (18, true, 8), (19, true, 11), (20, true, 11), (22, true, 11), (23, true, 12), (25, true, 12), (27, true, 12), (29, true, 12), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 12), (37, true, 11), (39, true, 11), (40, true, 11), (42, true, 12), (44, true, 12), (46, true, 12), (48, true, 10), (50, true, 2), (51, true, 11), (53, true, 11), (55, true, 11), (56, true, 2), (57, true, 10), (58, true, 4), (59, true, 8), (60, true, 12), (63, true, 12), (64, true, 11), (65, true, 11), (66, true, 11), (67, true, 12), (69, true, 11), (70, true, 11), (71, true, 11), (76, true, 11), (77, true, 22), (79, true, 12), (81, true, 10), (82, true, 2), (84, true, 12), (86, true, 12), (88, true, 12), (91, true, 1), (92, true, 10), (93, true, 22), (96, true, 22), (97, true, 22), (98, true, 22), (99, true, 22), (101, true, 22), (103, true, 22), (106, true, 22), (107, true, 22), (108, false, 98), (109, true, 22), (110, true, 22), (111, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse233_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf467 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse233)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 4), (7, true, 10), (8, true, 10), (9, true, 6), (10, true, 2), (11, true, 8), (12, true, 10), (13, true, 10), (14, true, 10), (16, true, 4), (17, true, 4), (19, true, 10), (21, true, 10), (22, true, 10), (24, true, 4), (26, true, 4), (28, true, 4), (30, true, 4), (35, true, 4), (36, true, 38), (38, true, 10), (41, true, 10), (43, true, 4), (45, true, 4), (47, true, 4), (49, true, 2), (50, true, 2), (52, true, 10), (54, true, 10), (55, true, 10), (56, true, 4), (58, true, 4), (60, true, 4), (61, true, 2), (62, true, 2), (64, true, 20), (68, true, 4), (72, true, 20), (73, true, 6), (74, true, 4), (75, true, 10), (77, true, 10), (78, true, 10), (80, true, 4), (83, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (89, true, 4), (90, true, 1), (93, true, 10), (94, true, 10), (95, true, 6), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (101, true, 10), (104, true, 8), (106, true, 10), (107, true, 10), (108, true, 10), (109, false, 40), (110, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse233_subset r hr


end ProofLab.Erdos1011N41
