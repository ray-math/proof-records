import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse299

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf598 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse299)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 2), (12, true, 2), (13, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 4), (29, true, 2), (30, true, 22), (31, true, 40), (32, true, 2), (33, true, 38), (34, true, 2), (35, true, 20), (39, true, 1), (40, true, 1), (42, true, 2), (43, true, 1), (44, true, 2), (46, true, 21), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 4), (55, true, 1), (57, true, 1), (59, true, 1), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 4), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 1), (76, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (83, true, 2), (84, true, 4), (86, true, 1), (87, true, 1), (88, true, 4), (90, true, 4), (91, true, 1), (92, true, 2), (93, true, 2), (95, true, 40), (96, true, 2), (98, true, 62), (99, false, 38), (102, true, 26), (104, true, 2), (105, true, 2), (106, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse299_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf599 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse299)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (11, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (17, true, 1), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (29, true, 24), (31, true, 40), (32, true, 2), (33, true, 38), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 1), (46, true, 23), (47, true, 1), (48, true, 22), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 4), (56, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 2), (65, true, 4), (66, true, 2), (67, true, 1), (70, true, 2), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 2), (77, true, 2), (78, true, 2), (79, true, 4), (81, true, 1), (82, true, 1), (83, true, 2), (84, true, 4), (85, true, 2), (89, true, 4), (90, true, 4), (91, true, 1), (93, true, 2), (94, true, 2), (95, true, 40), (96, true, 2), (98, true, 40), (99, false, 38), (102, true, 28), (104, true, 2), (105, true, 24), (106, true, 4), (107, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse299_subset r hr


end ProofLab.Erdos1011N41
