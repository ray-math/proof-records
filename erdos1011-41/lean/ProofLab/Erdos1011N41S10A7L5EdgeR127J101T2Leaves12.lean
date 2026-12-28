import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse12)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 2), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 76), (16, true, 1), (17, true, 34), (18, true, 3), (19, true, 3), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 7), (29, true, 3), (30, true, 35), (31, true, 3), (32, true, 73), (33, true, 1), (34, true, 3), (35, true, 32), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 7), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 7), (54, true, 1), (55, true, 1), (56, true, 3), (57, true, 1), (58, true, 3), (59, true, 1), (60, true, 3), (61, true, 1), (62, true, 1), (64, true, 3), (65, true, 1), (66, true, 2), (68, true, 3), (69, true, 3), (70, true, 7), (71, true, 3), (72, true, 3), (74, true, 7), (75, true, 3), (76, true, 7), (78, true, 7), (79, true, 11), (80, true, 1), (81, true, 1), (83, true, 1), (84, true, 1), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 76), (90, true, 1), (94, false, 3), (96, true, 35), (98, true, 3), (99, false, 73), (101, true, 1), (102, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse12)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 2), (4, true, 4), (5, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 10), (13, true, 6), (14, true, 6), (15, true, 36), (16, true, 2), (17, true, 6), (20, true, 4), (21, true, 4), (22, true, 4), (28, true, 6), (29, true, 4), (31, true, 6), (32, true, 30), (36, true, 6), (37, true, 6), (38, true, 4), (39, true, 4), (40, true, 4), (45, true, 6), (46, true, 4), (47, true, 4), (48, true, 4), (53, true, 6), (54, true, 2), (55, true, 2), (56, true, 6), (60, true, 6), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 6), (65, true, 2), (66, true, 2), (67, true, 2), (70, true, 6), (73, true, 6), (77, true, 6), (78, true, 6), (79, true, 12), (82, true, 1), (85, true, 2), (86, true, 6), (87, true, 6), (88, true, 4), (89, true, 36), (94, false, 4), (98, true, 6), (99, false, 30), (102, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
