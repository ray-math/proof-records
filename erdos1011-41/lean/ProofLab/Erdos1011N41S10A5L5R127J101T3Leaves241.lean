import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse241

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf482 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse241)
    (cert := [(0, true, 15), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (11, true, 10), (12, true, 10), (13, true, 5), (14, true, 6), (16, true, 6), (18, true, 5), (20, true, 5), (21, true, 5), (23, true, 6), (25, true, 3), (26, true, 3), (28, true, 6), (29, true, 6), (31, true, 15), (32, true, 15), (33, true, 9), (35, true, 6), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 6), (42, true, 6), (44, true, 6), (47, true, 6), (48, true, 5), (50, true, 5), (51, true, 5), (52, true, 6), (54, true, 6), (56, true, 6), (59, true, 6), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 6), (65, true, 5), (66, true, 5), (67, true, 5), (73, true, 5), (75, true, 10), (78, true, 6), (80, true, 2), (82, true, 4), (83, true, 6), (86, true, 2), (87, true, 4), (89, true, 6), (92, true, 1), (93, true, 4), (94, true, 15), (95, true, 5), (96, true, 5), (97, true, 15), (98, true, 15), (99, true, 10), (100, true, 15), (102, true, 10), (104, true, 10), (107, true, 15), (108, true, 10), (109, true, 15), (110, true, 15), (111, false, 50), (112, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse241_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf483 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse241)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 10), (5, true, 2), (6, true, 8), (7, true, 10), (8, true, 10), (9, true, 8), (10, true, 10), (11, true, 10), (12, true, 10), (15, true, 2), (17, true, 2), (18, true, 8), (19, true, 2), (20, true, 10), (21, true, 2), (22, true, 8), (24, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (34, true, 68), (36, true, 2), (37, true, 10), (38, true, 10), (39, true, 10), (41, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (62, true, 20), (64, true, 2), (68, true, 12), (69, true, 8), (70, true, 10), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 12), (76, true, 4), (77, true, 10), (79, true, 2), (81, true, 2), (84, true, 2), (85, true, 2), (88, true, 2), (90, true, 2), (91, true, 3), (94, true, 10), (95, true, 8), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (102, true, 10), (109, true, 10), (110, true, 10), (111, true, 10), (112, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse241_subset r hr


end ProofLab.Erdos1011N41
