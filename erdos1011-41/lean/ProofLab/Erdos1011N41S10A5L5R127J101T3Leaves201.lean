import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse201

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf402 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse201)
    (cert := [(1, true, 2), (2, true, 10), (3, true, 6), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 2), (10, true, 2), (12, true, 8), (13, true, 10), (17, true, 10), (18, true, 10), (20, true, 2), (22, true, 2), (23, true, 10), (24, true, 10), (26, true, 10), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 10), (38, true, 10), (39, true, 10), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (48, true, 8), (49, true, 2), (50, true, 10), (53, true, 10), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 20), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 12), (70, true, 4), (71, true, 10), (75, true, 12), (77, true, 8), (79, true, 10), (80, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 3), (90, true, 10), (91, true, 8), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (98, true, 10), (99, true, 10), (106, true, 10), (107, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse201_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf403 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse201)
    (cert := [(0, true, 90), (1, true, 18), (5, true, 90), (6, true, 90), (7, true, 90), (11, true, 72), (13, true, 90), (14, true, 90), (15, true, 18), (16, true, 72), (17, true, 90), (18, true, 18), (19, true, 72), (20, true, 18), (21, true, 18), (23, true, 90), (24, true, 90), (25, true, 60), (26, true, 10), (27, true, 20), (28, true, 18), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 10), (35, true, 10), (36, true, 70), (37, true, 90), (40, true, 90), (41, true, 18), (43, true, 18), (44, true, 18), (47, true, 18), (49, true, 90), (50, true, 72), (51, true, 18), (52, true, 90), (54, true, 18), (56, true, 18), (58, true, 18), (59, true, 18), (61, true, 100), (62, true, 80), (63, true, 18), (66, true, 180), (72, true, 90), (73, true, 40), (74, true, 10), (76, true, 30), (77, true, 100), (78, true, 10), (79, true, 100), (81, true, 18), (82, true, 18), (84, true, 18), (86, true, 18), (87, true, 18), (88, true, 18), (89, true, 27), (90, true, 90), (91, true, 72), (92, true, 90), (93, true, 90), (94, true, 90), (95, true, 90), (96, false, 72), (98, true, 90), (99, true, 90), (106, true, 90), (108, false, 612)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse201_subset r hr


end ProofLab.Erdos1011N41
