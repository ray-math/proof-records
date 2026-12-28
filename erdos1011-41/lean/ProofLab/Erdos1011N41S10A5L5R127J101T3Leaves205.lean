import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse205

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf410 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse205)
    (cert := [(0, true, 84), (1, true, 84), (3, true, 21), (4, true, 126), (5, true, 105), (6, true, 84), (7, true, 84), (8, true, 105), (10, true, 21), (11, true, 25), (13, true, 25), (15, true, 42), (17, true, 42), (19, true, 42), (21, true, 25), (22, true, 25), (23, true, 25), (24, true, 25), (26, true, 126), (27, true, 84), (28, true, 42), (31, true, 25), (32, true, 42), (33, true, 42), (34, true, 42), (36, true, 25), (37, true, 9), (39, true, 16), (41, true, 25), (42, true, 25), (43, true, 42), (44, true, 42), (46, true, 42), (47, true, 9), (49, true, 16), (51, true, 25), (52, true, 25), (53, true, 25), (54, true, 63), (55, true, 63), (57, true, 9), (58, true, 16), (60, true, 63), (61, true, 63), (62, true, 126), (64, true, 25), (66, true, 7), (67, true, 18), (68, true, 25), (71, true, 11), (72, true, 14), (73, true, 25), (74, true, 25), (75, true, 17), (76, true, 84), (77, true, 84), (78, true, 84), (79, true, 84), (80, true, 210), (81, true, 84), (82, true, 231), (83, false, 147), (85, true, 210), (86, true, 210), (87, true, 42), (88, true, 210), (89, true, 63), (90, true, 84), (91, true, 147), (92, true, 105), (93, true, 126), (94, true, 105), (95, true, 63), (96, true, 42), (97, true, 231), (98, false, 126), (99, false, 42), (100, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse205_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf411 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse205)
    (cert := [(2, true, 6), (3, true, 12), (5, true, 6), (6, true, 6), (7, true, 12), (8, true, 6), (9, true, 6), (12, true, 2), (14, true, 2), (15, true, 3), (16, true, 3), (18, true, 3), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 6), (29, true, 12), (30, true, 6), (31, true, 2), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 2), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 3), (44, true, 3), (45, true, 3), (48, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 9), (56, true, 2), (59, true, 3), (60, true, 6), (62, true, 9), (63, true, 2), (65, true, 2), (69, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (75, true, 1), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 12), (81, true, 6), (82, true, 12), (85, true, 18), (86, true, 18), (88, true, 9), (89, true, 12), (90, true, 3), (91, true, 18), (92, true, 12), (93, true, 12), (94, true, 12), (95, true, 6), (96, true, 12), (97, true, 12), (98, false, 6), (99, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse205_subset r hr


end ProofLab.Erdos1011N41
