import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse242

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf484 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse242)
    (cert := [(0, true, 90), (2, true, 90), (3, true, 18), (5, true, 72), (6, true, 90), (9, true, 90), (10, true, 36), (11, true, 54), (12, true, 90), (13, true, 18), (15, true, 72), (16, true, 90), (17, true, 18), (19, true, 18), (20, true, 90), (21, true, 54), (22, true, 36), (23, true, 90), (25, true, 18), (28, true, 18), (29, true, 18), (31, true, 18), (33, true, 612), (35, true, 18), (37, true, 90), (38, true, 90), (40, true, 90), (42, true, 18), (44, true, 18), (46, true, 18), (48, true, 18), (51, true, 90), (52, true, 90), (54, true, 10), (56, true, 80), (57, true, 18), (59, true, 18), (61, true, 18), (63, true, 18), (64, true, 10), (65, true, 100), (66, true, 10), (67, true, 60), (68, true, 18), (71, true, 180), (73, true, 90), (74, true, 100), (76, true, 10), (77, true, 40), (78, true, 10), (79, true, 20), (80, true, 10), (81, true, 100), (82, true, 18), (85, true, 18), (86, true, 18), (89, true, 18), (91, true, 18), (92, true, 18), (93, true, 27), (94, true, 90), (95, true, 90), (96, true, 72), (97, true, 90), (98, true, 90), (99, true, 90), (100, true, 90), (101, false, 162), (102, true, 90), (109, true, 90), (110, true, 90), (111, true, 90), (113, false, 612)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse242_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf485 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse242)
    (cert := [(0, true, 4), (1, true, 1), (2, true, 4), (4, true, 4), (7, true, 4), (8, true, 3), (9, true, 4), (13, true, 4), (14, true, 4), (18, true, 1), (19, true, 1), (20, true, 4), (21, true, 4), (24, true, 4), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (32, true, 27), (34, true, 1), (36, true, 23), (39, true, 4), (41, true, 4), (43, true, 1), (45, true, 1), (47, true, 1), (49, true, 1), (50, true, 4), (53, true, 4), (55, true, 4), (58, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (64, true, 8), (69, true, 1), (70, true, 4), (71, true, 4), (72, true, 4), (74, true, 4), (75, true, 4), (81, true, 4), (83, true, 1), (84, true, 1), (87, true, 1), (88, true, 1), (90, true, 1), (92, true, 1), (93, true, 1), (94, true, 4), (95, true, 3), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (102, true, 4), (105, true, 19), (109, true, 4), (110, true, 4), (111, true, 4), (112, true, 27), (114, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse242_subset r hr


end ProofLab.Erdos1011N41
