import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse140

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf280 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse140)
    (cert := [(0, true, 5), (1, true, 5), (4, true, 5), (5, true, 5), (6, true, 3), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (12, true, 2), (13, true, 2), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 5), (22, true, 1), (23, true, 1), (26, true, 2), (27, true, 2), (31, true, 2), (32, true, 5), (33, true, 8), (35, true, 5), (36, true, 5), (37, true, 2), (38, true, 100), (41, true, 10), (42, true, 10), (44, true, 10), (45, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 10), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 2), (62, true, 2), (63, true, 2), (65, true, 1), (66, true, 1), (69, true, 20), (71, true, 2), (73, true, 20), (75, true, 10), (77, true, 20), (78, true, 5), (80, true, 5), (83, true, 1), (84, true, 1), (85, true, 2), (87, true, 1), (89, true, 1), (91, true, 2), (93, true, 1), (94, true, 1), (95, true, 2), (96, true, 3), (97, true, 5), (98, true, 5), (101, true, 5), (102, true, 5), (103, true, 5), (104, false, 8), (106, true, 5), (107, true, 5), (109, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse140_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf281 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse140)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (6, true, 3), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 2), (14, true, 2), (15, true, 5), (16, true, 5), (18, true, 5), (19, true, 5), (20, true, 10), (24, true, 2), (25, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 5), (33, true, 53), (34, true, 25), (35, true, 5), (36, true, 5), (37, true, 2), (39, true, 5), (40, true, 10), (42, true, 10), (43, true, 25), (46, true, 2), (47, true, 2), (50, true, 2), (52, true, 2), (53, true, 10), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 1), (60, true, 1), (61, true, 2), (64, true, 2), (66, true, 1), (67, true, 1), (68, true, 20), (70, true, 2), (72, true, 5), (73, true, 15), (74, true, 10), (76, true, 20), (78, true, 5), (79, true, 5), (81, true, 1), (82, true, 1), (86, true, 2), (88, true, 2), (90, true, 2), (92, true, 2), (95, true, 2), (96, true, 3), (99, true, 5), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 5), (104, false, 53), (106, true, 30), (107, true, 5), (109, true, 5), (110, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse140_subset r hr


end ProofLab.Erdos1011N41
