import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse26)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 47), (14, true, 2), (15, true, 22), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 22), (29, true, 1), (30, true, 44), (32, true, 2), (33, true, 1), (34, true, 2), (35, true, 1), (36, true, 20), (37, true, 1), (38, true, 1), (39, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 2), (53, true, 2), (56, true, 2), (57, true, 2), (59, true, 4), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 2), (66, true, 1), (67, true, 2), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 2), (73, true, 2), (74, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (81, true, 2), (84, true, 4), (85, true, 4), (86, true, 6), (88, true, 1), (89, true, 1), (90, true, 1), (93, true, 46), (94, true, 2), (95, true, 2), (96, true, 2), (98, false, 20), (99, true, 23), (103, true, 2), (104, false, 1), (106, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse26)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 20), (13, true, 22), (14, true, 22), (15, true, 186), (16, true, 22), (17, true, 2), (19, true, 2), (20, true, 11), (21, true, 11), (22, true, 11), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 24), (28, true, 186), (31, true, 20), (32, true, 22), (34, true, 2), (35, true, 11), (36, true, 164), (37, true, 11), (38, true, 11), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (47, true, 24), (48, true, 11), (49, true, 11), (50, true, 11), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 10), (60, true, 14), (61, true, 11), (62, true, 11), (63, true, 11), (65, true, 2), (66, true, 11), (67, true, 22), (68, true, 11), (69, true, 11), (70, true, 11), (71, true, 2), (73, true, 2), (75, true, 24), (76, true, 2), (78, true, 2), (80, true, 24), (81, true, 2), (82, true, 18), (83, true, 6), (85, true, 24), (87, true, 46), (91, true, 2), (92, true, 9), (93, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (98, false, 164), (99, true, 186), (103, true, 22), (106, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse26_subset r hr


end ProofLab.Erdos1011N41
