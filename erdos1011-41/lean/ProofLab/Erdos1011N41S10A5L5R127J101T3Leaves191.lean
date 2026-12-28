import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse191

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf382 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse191)
    (cert := [(0, true, 18), (3, true, 18), (6, true, 18), (9, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (17, true, 6), (20, true, 6), (21, true, 18), (23, true, 18), (25, true, 18), (28, true, 6), (29, true, 6), (31, true, 6), (33, true, 6), (35, true, 18), (36, true, 18), (37, true, 6), (38, true, 18), (42, true, 18), (44, true, 18), (47, true, 6), (48, true, 6), (50, true, 6), (52, true, 6), (56, true, 18), (58, true, 18), (60, true, 18), (62, true, 6), (63, true, 6), (66, true, 6), (67, true, 6), (69, true, 2), (70, true, 2), (71, true, 20), (72, true, 10), (73, true, 2), (75, true, 6), (77, true, 2), (78, true, 20), (79, true, 2), (80, true, 10), (81, true, 2), (82, true, 2), (83, true, 20), (85, true, 36), (87, true, 18), (89, true, 6), (90, true, 6), (92, true, 6), (94, true, 6), (97, true, 6), (98, true, 6), (99, true, 3), (100, true, 18), (103, true, 18), (104, true, 18), (106, true, 18), (109, true, 18), (110, true, 18), (112, true, 18), (114, false, 54), (115, true, 18), (116, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse191_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf383 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse191)
    (cert := [(1, true, 51), (2, true, 60), (4, true, 9), (5, true, 51), (7, true, 54), (8, true, 9), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 42), (16, true, 50), (18, true, 6), (19, true, 6), (22, true, 110), (24, true, 110), (26, true, 110), (27, true, 6), (30, true, 6), (32, true, 6), (34, true, 6), (37, true, 6), (38, true, 60), (39, true, 50), (40, true, 60), (41, true, 10), (42, true, 40), (43, true, 60), (44, true, 30), (45, true, 20), (46, true, 6), (49, true, 6), (51, true, 6), (53, true, 6), (54, true, 60), (55, true, 10), (56, true, 40), (57, true, 60), (58, true, 50), (59, true, 60), (60, true, 30), (61, true, 20), (62, true, 6), (64, true, 6), (65, true, 6), (68, true, 6), (72, true, 220), (74, true, 3), (76, true, 3), (80, true, 220), (84, true, 110), (86, true, 220), (87, true, 110), (88, true, 6), (91, true, 6), (93, true, 6), (95, true, 6), (96, true, 6), (98, true, 6), (99, true, 49), (101, true, 60), (102, true, 60), (104, true, 18), (105, true, 60), (106, true, 60), (107, false, 50), (109, true, 60), (110, true, 60), (115, false, 1154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse191_subset r hr


end ProofLab.Erdos1011N41
