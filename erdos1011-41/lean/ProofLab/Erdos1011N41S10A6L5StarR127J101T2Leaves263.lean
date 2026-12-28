import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse263

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf526 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse263)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (29, true, 38), (30, true, 2), (31, true, 18), (32, true, 16), (34, true, 1), (36, true, 1), (38, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 1), (45, true, 1), (47, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 40), (53, true, 2), (54, true, 18), (55, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (63, true, 2), (64, true, 1), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (70, true, 1), (71, true, 2), (72, true, 2), (74, true, 2), (75, true, 4), (76, true, 2), (78, true, 2), (79, true, 4), (81, true, 2), (82, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 38), (90, true, 2), (94, false, 38), (97, false, 2), (98, true, 26), (99, true, 42), (100, true, 2), (102, true, 18), (103, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse263_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf527 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse263)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (16, true, 1), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (26, true, 4), (28, true, 2), (29, true, 38), (30, true, 2), (31, true, 20), (33, true, 2), (35, true, 1), (37, true, 1), (38, true, 1), (39, true, 18), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 20), (57, true, 2), (58, true, 40), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 1), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 1), (69, true, 1), (71, true, 2), (73, true, 2), (74, true, 2), (75, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 38), (90, true, 2), (91, true, 2), (94, false, 38), (97, false, 2), (98, true, 68), (99, true, 2), (101, true, 2), (102, true, 20), (103, true, 2), (104, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse263_subset r hr


end ProofLab.Erdos1011N41
