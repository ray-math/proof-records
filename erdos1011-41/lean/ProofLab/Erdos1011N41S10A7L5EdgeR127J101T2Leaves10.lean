import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse10)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 24), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 44), (17, true, 28), (21, true, 2), (22, true, 4), (23, true, 4), (24, true, 2), (25, true, 2), (26, true, 4), (31, true, 6), (33, true, 4), (34, true, 42), (35, true, 20), (36, true, 20), (40, true, 6), (41, true, 38), (42, true, 6), (43, true, 2), (44, true, 4), (49, true, 6), (50, true, 4), (51, true, 2), (52, true, 2), (53, true, 4), (55, true, 6), (60, true, 2), (61, true, 4), (62, true, 2), (64, true, 2), (65, true, 8), (68, true, 12), (69, true, 6), (71, true, 12), (72, true, 4), (73, true, 2), (76, true, 6), (79, true, 6), (81, true, 4), (82, true, 2), (83, true, 6), (84, true, 12), (85, true, 3), (88, true, 4), (90, true, 4), (91, true, 4), (93, false, 38), (97, true, 4), (100, true, 42), (101, false, 20), (102, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse10)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 20), (10, true, 22), (11, true, 22), (12, true, 44), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 22), (17, true, 186), (18, true, 22), (19, true, 2), (20, true, 2), (21, true, 11), (24, true, 11), (26, true, 11), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 24), (32, true, 22), (33, true, 22), (34, true, 184), (37, true, 22), (38, true, 2), (39, true, 11), (41, true, 164), (42, true, 11), (43, true, 11), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 24), (50, true, 11), (52, true, 11), (54, true, 11), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 6), (61, true, 18), (63, true, 11), (64, true, 22), (66, true, 2), (67, true, 22), (68, true, 11), (70, true, 11), (71, true, 22), (74, true, 2), (75, true, 2), (76, true, 24), (77, true, 2), (78, true, 2), (79, true, 24), (80, true, 2), (81, true, 18), (82, true, 6), (83, true, 24), (84, true, 46), (86, true, 2), (87, true, 9), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (93, false, 164), (95, false, 22), (97, true, 22), (100, true, 184), (102, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse10_subset r hr


end ProofLab.Erdos1011N41
