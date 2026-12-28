import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse20)
    (cert := [(0, true, 1), (1, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (10, true, 11), (11, true, 1), (12, true, 9), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 11), (20, true, 1), (21, true, 1), (22, true, 14), (23, true, 4), (24, true, 1), (25, true, 1), (27, true, 1), (28, true, 2), (31, true, 1), (32, true, 1), (34, true, 1), (36, true, 1), (37, true, 10), (38, true, 10), (39, true, 13), (42, true, 2), (43, true, 9), (46, true, 2), (47, true, 1), (49, true, 1), (50, true, 2), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 2), (59, true, 2), (61, true, 4), (62, true, 4), (66, true, 2), (67, true, 4), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 4), (76, true, 1), (78, true, 14), (79, true, 11), (81, true, 1), (84, false, 10), (85, true, 10), (86, false, 13), (87, true, 2), (88, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse20)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (10, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 14), (24, true, 1), (26, true, 2), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (37, true, 1), (38, true, 1), (39, true, 13), (40, true, 1), (41, true, 1), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 1), (48, true, 11), (50, true, 2), (51, true, 11), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (63, true, 1), (64, true, 3), (65, true, 2), (68, true, 4), (69, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 4), (76, true, 1), (77, true, 1), (78, true, 13), (79, true, 1), (80, true, 1), (81, true, 1), (84, false, 1), (85, true, 1), (86, false, 13), (87, true, 12), (89, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse20_subset r hr


end ProofLab.Erdos1011N41
