import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(2, true, 14), (4, true, 14), (5, true, 28), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 28), (14, true, 14), (15, true, 8), (16, true, 252), (17, true, 14), (18, true, 21), (19, true, 21), (20, true, 6), (21, true, 6), (23, true, 7), (25, true, 7), (26, true, 7), (28, true, 4), (29, true, 2), (31, true, 6), (32, true, 2), (33, true, 4), (34, true, 6), (36, true, 12), (38, true, 8), (39, true, 14), (40, true, 30), (41, true, 208), (42, true, 14), (45, true, 6), (46, true, 7), (48, true, 7), (49, true, 14), (50, true, 35), (51, true, 7), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 20), (57, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 20), (67, true, 7), (68, true, 14), (70, true, 6), (71, true, 7), (72, true, 14), (75, true, 21), (76, true, 6), (77, true, 6), (78, true, 20), (79, true, 6), (80, true, 6), (81, true, 20), (83, true, 6), (84, true, 20), (85, true, 20), (86, true, 34), (87, true, 6), (88, true, 1), (89, true, 14), (90, true, 44), (91, true, 14), (92, true, 222), (93, true, 14), (97, false, 14), (99, false, 30), (100, false, 208), (101, false, 7), (102, false, 7), (104, true, 14), (106, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 22), (14, true, 14), (15, true, 14), (16, true, 224), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 6), (22, true, 6), (24, true, 7), (25, true, 7), (27, true, 7), (29, true, 6), (30, true, 6), (32, true, 6), (34, true, 2), (35, true, 4), (36, true, 8), (37, true, 8), (38, true, 4), (39, true, 14), (40, true, 30), (41, true, 180), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 6), (46, true, 7), (47, true, 7), (50, true, 7), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 20), (58, true, 7), (59, true, 7), (60, true, 7), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 20), (67, true, 7), (68, true, 7), (69, true, 7), (70, true, 6), (72, true, 14), (73, true, 7), (74, true, 14), (75, true, 7), (76, true, 6), (77, true, 6), (78, true, 20), (79, true, 6), (80, true, 6), (81, true, 20), (82, true, 6), (84, true, 20), (85, true, 20), (86, true, 34), (87, true, 6), (88, true, 1), (89, true, 14), (90, true, 30), (91, true, 14), (92, true, 194), (97, false, 14), (99, false, 30), (100, false, 180), (104, true, 14), (105, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
