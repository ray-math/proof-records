import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse165

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf330 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse165)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (15, true, 4), (17, true, 2), (19, true, 2), (20, true, 1), (21, true, 1), (23, true, 4), (24, true, 4), (26, true, 4), (28, true, 4), (30, true, 8), (32, true, 80), (33, true, 4), (35, true, 132), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (43, true, 53), (44, true, 2), (46, true, 2), (47, true, 1), (48, true, 48), (51, true, 4), (53, true, 4), (54, true, 4), (56, true, 4), (57, true, 8), (58, true, 2), (60, true, 2), (61, true, 2), (63, true, 4), (64, true, 4), (65, true, 2), (66, true, 2), (68, true, 4), (69, true, 8), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 4), (75, true, 2), (76, true, 4), (81, true, 1), (82, true, 5), (85, true, 4), (86, true, 4), (87, true, 8), (88, true, 2), (89, true, 2), (90, true, 4), (91, true, 8), (92, true, 4), (94, true, 8), (96, true, 8), (98, true, 2), (100, true, 4), (101, true, 84), (102, true, 4), (103, true, 4), (104, false, 80), (106, true, 136), (107, true, 8), (108, true, 8), (109, true, 57), (110, false, 3), (111, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse165_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf331 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse165)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (8, true, 10), (10, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 2), (21, true, 6), (22, true, 10), (25, true, 10), (27, true, 10), (29, true, 10), (31, true, 20), (32, true, 190), (33, true, 10), (34, true, 10), (37, true, 130), (38, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 135), (45, true, 6), (46, true, 6), (47, true, 5), (49, true, 10), (50, true, 200), (51, true, 10), (52, true, 120), (53, true, 10), (55, true, 10), (56, true, 10), (57, true, 20), (58, true, 6), (59, true, 6), (62, true, 6), (63, true, 10), (64, true, 10), (67, true, 10), (68, true, 10), (69, true, 20), (70, true, 6), (71, true, 4), (73, true, 6), (74, true, 10), (76, true, 4), (77, true, 8), (78, true, 4), (79, true, 2), (80, true, 5), (81, true, 2), (82, true, 9), (83, true, 2), (84, true, 10), (86, true, 10), (87, true, 20), (89, true, 10), (90, true, 10), (91, true, 20), (93, true, 10), (95, true, 20), (96, true, 20), (97, true, 1), (98, true, 4), (99, true, 10), (101, true, 200), (102, true, 10), (103, true, 10), (104, false, 190), (106, true, 20), (107, true, 130), (108, true, 10), (109, true, 155), (110, false, 11), (111, true, 210), (113, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse165_subset r hr


end ProofLab.Erdos1011N41
