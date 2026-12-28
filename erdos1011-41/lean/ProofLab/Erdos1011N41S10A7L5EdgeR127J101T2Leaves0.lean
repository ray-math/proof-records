import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 5), (6, true, 5), (7, true, 5), (9, true, 5), (10, true, 75), (11, true, 15), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 295), (21, true, 19), (22, true, 1), (24, true, 5), (25, true, 15), (27, true, 5), (28, true, 5), (29, true, 10), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (35, true, 5), (36, true, 15), (37, true, 135), (38, true, 70), (39, true, 70), (41, true, 19), (42, true, 1), (43, true, 10), (44, true, 10), (46, true, 20), (48, true, 20), (50, true, 1), (51, true, 19), (52, true, 20), (54, true, 20), (56, true, 20), (57, true, 4), (59, true, 18), (60, true, 8), (61, true, 18), (62, true, 40), (63, true, 10), (64, true, 15), (66, true, 15), (68, true, 40), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 40), (74, true, 10), (75, true, 5), (76, true, 15), (77, true, 5), (78, true, 140), (83, false, 5), (85, false, 15), (86, false, 135), (89, false, 20), (90, false, 70), (91, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 38), (5, true, 66), (6, true, 38), (7, true, 2), (8, true, 6), (9, true, 38), (10, true, 2), (11, true, 6), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 112), (16, true, 2), (17, true, 2), (18, true, 134), (19, true, 16), (20, true, 24), (21, true, 8), (23, true, 1), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 8), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 36), (35, true, 74), (36, true, 6), (37, true, 126), (40, true, 112), (41, true, 8), (44, true, 8), (45, true, 8), (47, true, 14), (48, true, 8), (49, true, 8), (52, true, 8), (53, true, 8), (55, true, 22), (56, true, 8), (58, true, 8), (59, true, 8), (62, true, 16), (65, true, 8), (67, true, 16), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 16), (74, true, 4), (75, true, 2), (76, true, 6), (77, true, 2), (78, true, 128), (79, true, 2), (83, false, 74), (85, false, 6), (86, false, 126), (87, false, 14), (88, false, 22), (89, false, 8), (91, true, 112), (92, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
