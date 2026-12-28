import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse50)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 8), (18, true, 6), (19, true, 6), (21, true, 2), (23, true, 2), (24, true, 2), (27, true, 8), (28, true, 2), (29, true, 2), (31, true, 8), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 8), (38, true, 6), (39, true, 6), (41, true, 2), (42, true, 2), (46, true, 2), (47, true, 2), (50, true, 4), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 4), (58, true, 6), (64, true, 2), (66, true, 1), (67, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (74, true, 2), (75, true, 2), (76, true, 2), (78, false, 8), (79, true, 8), (81, true, 6), (82, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse50_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse50)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (19, true, 20), (20, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 18), (36, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 18), (45, true, 4), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 1), (68, true, 2), (69, true, 2), (71, true, 2), (73, true, 20), (75, true, 2), (76, true, 2), (79, false, 2), (80, false, 6), (81, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse50_subset r hr


end ProofLab.Erdos1011N41
