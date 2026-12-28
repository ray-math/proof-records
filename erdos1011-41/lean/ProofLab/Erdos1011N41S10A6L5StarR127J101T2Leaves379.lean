import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse379

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf758 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse379)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 9), (12, true, 1), (13, true, 1), (14, true, 5), (16, true, 5), (19, true, 5), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 11), (26, true, 10), (27, true, 10), (28, true, 65), (30, true, 10), (31, true, 9), (32, true, 1), (33, true, 65), (34, true, 55), (37, true, 5), (39, true, 10), (41, true, 5), (42, true, 5), (44, true, 10), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 11), (51, true, 5), (52, true, 5), (54, true, 5), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 8), (61, true, 3), (62, true, 5), (63, true, 10), (65, true, 1), (66, true, 10), (67, true, 5), (70, true, 5), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 1), (77, true, 1), (78, true, 11), (80, true, 1), (81, true, 1), (82, true, 11), (84, true, 1), (85, true, 11), (88, true, 8), (89, true, 1), (90, true, 2), (92, true, 1), (93, true, 4), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (100, true, 65), (101, true, 9), (102, true, 20), (103, true, 65), (104, false, 55), (105, true, 10), (106, true, 30), (110, true, 10), (111, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse379_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf759 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse379)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 8), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (25, true, 2), (26, true, 18), (27, true, 2), (28, true, 2), (29, true, 2), (33, true, 20), (35, true, 2), (36, true, 6), (38, true, 16), (40, true, 2), (43, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (60, true, 2), (64, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (79, true, 2), (83, true, 2), (86, true, 2), (87, true, 2), (91, true, 1), (94, true, 2), (95, true, 2), (97, true, 2), (100, true, 4), (102, true, 20), (103, true, 20), (104, true, 2), (105, false, 8), (106, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse379_subset r hr


end ProofLab.Erdos1011N41
