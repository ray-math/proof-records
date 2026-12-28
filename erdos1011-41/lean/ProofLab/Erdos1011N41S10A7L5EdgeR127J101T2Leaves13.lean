import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13)
    (cert := [(0, true, 6), (1, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 12), (13, true, 6), (14, true, 5), (15, true, 58), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 1), (20, true, 1), (21, true, 3), (23, true, 3), (25, true, 3), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 4), (31, true, 3), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 52), (37, true, 6), (38, true, 1), (40, true, 3), (42, true, 3), (43, true, 3), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (49, true, 7), (50, true, 3), (52, true, 3), (55, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (62, true, 7), (63, true, 3), (64, true, 3), (65, true, 3), (67, true, 1), (68, true, 3), (70, true, 6), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 1), (76, true, 1), (78, true, 7), (79, true, 1), (80, true, 1), (82, true, 7), (83, true, 1), (84, true, 4), (85, true, 3), (88, true, 7), (90, true, 13), (91, true, 1), (92, true, 2), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 58), (97, true, 6), (101, false, 6), (103, true, 6), (105, true, 6), (106, false, 52), (107, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 6), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 24), (22, true, 2), (23, true, 2), (24, true, 1), (25, true, 1), (30, true, 4), (32, true, 3), (33, true, 3), (34, true, 3), (36, true, 27), (39, true, 2), (41, true, 24), (42, true, 2), (43, true, 2), (48, true, 4), (50, true, 1), (51, true, 1), (53, true, 2), (54, true, 2), (60, true, 2), (61, true, 2), (63, true, 1), (65, true, 2), (66, true, 3), (68, true, 1), (69, true, 1), (70, true, 3), (71, true, 1), (74, true, 6), (77, true, 4), (81, true, 4), (84, true, 3), (85, true, 1), (86, true, 3), (87, true, 1), (89, true, 8), (92, true, 2), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (99, false, 24), (101, false, 3), (103, true, 3), (105, true, 3), (106, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_subset r hr


end ProofLab.Erdos1011N41
