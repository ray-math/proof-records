import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse289

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf578 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse289)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 9), (7, true, 1), (8, true, 11), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (15, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (28, true, 2), (32, true, 2), (33, true, 2), (34, true, 21), (35, true, 19), (36, true, 2), (37, true, 11), (40, true, 2), (41, true, 9), (42, true, 2), (43, true, 2), (44, true, 9), (45, true, 2), (46, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (61, true, 2), (62, true, 4), (64, true, 4), (65, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (73, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (82, true, 1), (84, true, 2), (85, true, 2), (86, true, 21), (87, true, 2), (88, true, 2), (90, true, 23), (91, false, 19), (92, true, 13), (93, true, 2), (94, false, 9), (96, true, 2), (97, true, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse289_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf579 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse289)
    (cert := [(0, true, 2), (3, true, 4), (4, true, 2), (5, true, 14), (6, true, 2), (8, true, 14), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (29, true, 2), (30, true, 14), (31, true, 2), (33, true, 28), (34, true, 54), (35, true, 52), (38, true, 2), (39, true, 26), (42, true, 2), (43, true, 2), (44, true, 12), (46, true, 2), (47, true, 40), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 4), (63, true, 2), (64, true, 4), (65, true, 2), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 4), (74, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (80, true, 4), (81, true, 1), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 52), (87, true, 2), (88, true, 2), (90, true, 82), (91, false, 52), (93, true, 40), (94, false, 12), (95, true, 18), (96, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse289_subset r hr


end ProofLab.Erdos1011N41
