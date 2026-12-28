import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse115

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf230 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse115)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 10), (9, true, 12), (10, true, 12), (13, true, 12), (16, true, 12), (17, true, 2), (18, true, 8), (19, true, 12), (20, true, 6), (21, true, 4), (22, true, 12), (23, true, 10), (28, true, 8), (29, true, 2), (30, true, 12), (32, true, 12), (33, true, 12), (34, true, 24), (35, true, 12), (36, true, 12), (39, true, 372), (43, true, 22), (46, true, 22), (48, true, 22), (54, true, 22), (55, true, 10), (56, true, 12), (57, true, 6), (58, true, 12), (59, true, 4), (60, true, 2), (61, true, 12), (62, true, 8), (67, true, 10), (68, true, 12), (72, true, 44), (75, true, 44), (77, true, 22), (80, true, 44), (81, true, 22), (85, true, 22), (89, true, 22), (91, true, 4), (93, true, 18), (95, true, 22), (96, true, 11), (98, true, 12), (99, true, 24), (100, true, 12), (101, true, 12), (102, false, 12), (107, true, 12), (108, true, 36), (111, true, 12), (113, false, 372)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse115_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf231 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse115)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (20, true, 1), (22, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (32, true, 44), (33, true, 16), (34, true, 50), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 20), (41, true, 14), (42, true, 1), (44, true, 4), (45, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (56, true, 1), (57, true, 1), (60, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (74, true, 1), (76, true, 2), (78, true, 1), (79, true, 2), (82, true, 2), (83, true, 2), (84, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (92, true, 4), (94, true, 4), (97, true, 1), (98, true, 2), (99, true, 46), (100, true, 2), (101, true, 2), (102, false, 44), (107, true, 16), (108, true, 52), (110, false, 14), (111, true, 4), (112, false, 4), (113, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse115_subset r hr


end ProofLab.Erdos1011N41
