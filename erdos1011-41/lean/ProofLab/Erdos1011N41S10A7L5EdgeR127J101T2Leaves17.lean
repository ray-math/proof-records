import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse17)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 66), (4, true, 2), (6, true, 38), (7, true, 8), (8, true, 2), (10, true, 6), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 2), (16, true, 2), (17, true, 194), (18, true, 10), (19, true, 8), (21, true, 1), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 8), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 80), (32, true, 6), (33, true, 120), (34, true, 36), (36, true, 2), (37, true, 36), (38, true, 8), (42, true, 8), (44, true, 8), (45, true, 30), (46, true, 8), (47, true, 8), (52, true, 8), (53, true, 8), (55, true, 6), (56, true, 8), (57, true, 16), (61, true, 2), (62, true, 14), (65, true, 8), (67, true, 16), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 16), (73, true, 4), (74, true, 2), (75, true, 122), (76, true, 6), (77, true, 2), (78, true, 2), (81, false, 6), (82, true, 86), (83, false, 120), (84, false, 30), (85, false, 6), (86, false, 8), (87, true, 2), (88, false, 36), (89, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse17)
    (cert := [(0, true, 9), (3, true, 9), (5, true, 9), (7, true, 36), (8, true, 9), (9, true, 9), (10, true, 27), (11, true, 9), (12, true, 9), (13, true, 9), (14, true, 36), (15, true, 9), (16, true, 9), (17, true, 252), (19, true, 4), (20, true, 32), (23, true, 4), (24, true, 32), (25, true, 36), (26, true, 9), (27, true, 9), (28, true, 9), (29, true, 9), (30, true, 18), (31, true, 108), (32, true, 27), (33, true, 243), (35, true, 9), (38, true, 28), (39, true, 8), (40, true, 32), (41, true, 4), (43, true, 99), (46, true, 36), (48, true, 4), (49, true, 32), (50, true, 8), (51, true, 28), (53, true, 9), (54, true, 27), (56, true, 36), (58, true, 28), (59, true, 44), (60, true, 20), (62, true, 52), (63, true, 23), (64, true, 32), (66, true, 27), (67, true, 72), (68, true, 36), (69, true, 36), (70, true, 36), (71, true, 36), (72, true, 72), (73, true, 18), (74, true, 9), (75, true, 252), (76, true, 36), (77, true, 9), (81, false, 27), (82, true, 126), (83, false, 243), (86, false, 36), (89, true, 9), (90, false, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse17_subset r hr


end ProofLab.Erdos1011N41
