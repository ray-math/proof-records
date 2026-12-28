import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse39)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (6, true, 42), (8, true, 42), (9, true, 42), (10, true, 20), (12, true, 16), (13, true, 4), (14, true, 42), (15, true, 42), (16, true, 42), (18, true, 16), (19, true, 4), (20, true, 10), (22, true, 10), (23, true, 8), (24, true, 12), (27, true, 20), (29, true, 42), (30, true, 42), (32, true, 42), (33, true, 42), (34, true, 168), (35, true, 20), (36, true, 42), (38, true, 42), (39, true, 126), (42, true, 20), (43, true, 18), (44, true, 2), (45, true, 16), (47, true, 4), (48, true, 2), (50, true, 18), (51, true, 42), (53, true, 42), (54, true, 42), (56, true, 20), (58, true, 20), (59, true, 20), (61, true, 2), (62, true, 18), (67, true, 84), (68, true, 20), (70, true, 42), (72, true, 42), (73, true, 42), (74, true, 84), (80, true, 42), (83, true, 20), (84, true, 2), (85, true, 18), (88, true, 20), (90, true, 20), (92, true, 20), (94, true, 20), (95, true, 1), (98, true, 42), (99, true, 42), (100, true, 42), (101, true, 42), (103, true, 252), (104, true, 42), (105, true, 42), (106, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse39_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse39)
    (cert := [(2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 18), (11, true, 36), (13, true, 54), (14, true, 126), (15, true, 126), (16, true, 56), (17, true, 70), (19, true, 54), (21, true, 54), (25, true, 18), (26, true, 36), (28, true, 54), (29, true, 126), (30, true, 126), (31, true, 504), (35, true, 54), (36, true, 126), (37, true, 126), (40, true, 126), (41, true, 54), (43, true, 54), (46, true, 54), (49, true, 36), (50, true, 18), (51, true, 126), (52, true, 126), (54, true, 126), (55, true, 54), (57, true, 54), (60, true, 54), (62, true, 54), (63, true, 14), (64, true, 14), (65, true, 140), (66, true, 70), (67, true, 14), (69, true, 54), (71, true, 252), (73, true, 126), (74, true, 84), (75, true, 14), (76, true, 14), (77, true, 140), (78, true, 14), (79, true, 140), (81, true, 18), (82, true, 36), (85, true, 18), (86, true, 36), (87, true, 36), (89, true, 18), (91, true, 54), (93, true, 54), (94, true, 54), (95, true, 9), (96, true, 126), (97, true, 126), (100, true, 126), (101, true, 126), (104, true, 126), (105, true, 126), (107, false, 504)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse39_subset r hr


end ProofLab.Erdos1011N41
