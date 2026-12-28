import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse115

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf230 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse115)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 17), (3, true, 17), (6, true, 4), (7, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (24, true, 4), (25, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 41), (33, true, 4), (35, true, 4), (37, true, 2), (39, true, 2), (40, true, 13), (42, true, 4), (44, true, 4), (46, true, 4), (49, true, 4), (51, true, 4), (52, true, 4), (54, true, 4), (55, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 5), (63, true, 3), (65, true, 4), (67, true, 3), (69, true, 5), (73, true, 4), (76, true, 8), (78, true, 4), (81, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 2), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, false, 40), (97, true, 4), (98, true, 4), (99, false, 8), (100, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, false, 13), (106, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse115_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf231 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse115)
    (cert := [(0, true, 90), (3, true, 90), (4, true, 50), (5, true, 90), (8, true, 90), (9, true, 40), (10, true, 50), (11, true, 90), (14, true, 90), (15, true, 90), (18, true, 30), (19, true, 10), (20, true, 40), (21, true, 90), (23, true, 90), (24, true, 90), (26, true, 40), (27, true, 40), (28, true, 40), (29, true, 40), (31, true, 90), (32, true, 590), (34, true, 40), (36, true, 90), (37, true, 72), (38, true, 18), (41, true, 90), (43, true, 20), (45, true, 20), (47, true, 40), (48, true, 40), (50, true, 40), (53, true, 90), (54, true, 90), (55, true, 90), (56, true, 40), (58, true, 40), (59, true, 40), (60, true, 40), (62, true, 180), (64, true, 40), (66, true, 18), (67, true, 36), (68, true, 18), (70, true, 36), (71, true, 108), (72, true, 90), (74, true, 90), (75, true, 72), (77, true, 18), (78, true, 90), (79, true, 30), (80, true, 10), (82, true, 40), (84, true, 40), (85, true, 40), (86, true, 40), (88, true, 40), (89, true, 5), (90, true, 90), (91, true, 90), (92, true, 90), (93, true, 90), (94, true, 90), (95, true, 90), (96, false, 350), (97, true, 90), (98, true, 90), (104, true, 90), (106, true, 90), (107, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse115_subset r hr


end ProofLab.Erdos1011N41
