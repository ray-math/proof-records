import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse60

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf120 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse60)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 12), (15, true, 2), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 2), (23, true, 2), (24, true, 12), (25, true, 2), (26, true, 2), (27, true, 10), (30, true, 1), (33, true, 1), (34, true, 1), (35, true, 2), (37, true, 1), (39, true, 1), (40, true, 1), (42, true, 2), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 1), (49, true, 2), (51, true, 1), (52, true, 2), (54, true, 2), (56, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 16), (68, true, 2), (70, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse60_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf121 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse60)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 14), (15, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 14), (28, true, 2), (29, true, 2), (31, true, 1), (32, true, 12), (33, true, 1), (34, true, 1), (36, true, 2), (37, true, 1), (38, true, 1), (41, true, 1), (43, true, 2), (44, true, 1), (45, true, 2), (47, true, 1), (48, true, 2), (49, true, 1), (50, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (61, true, 4), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 14), (70, true, 4), (71, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse60_subset r hr


end ProofLab.Erdos1011N41
