import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse172

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf344 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse172)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 12), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (16, true, 2), (18, true, 2), (20, true, 2), (28, true, 2), (29, true, 2), (30, true, 16), (32, true, 10), (35, true, 2), (37, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (53, true, 2), (55, true, 4), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 2), (75, true, 18), (76, true, 6), (77, true, 2), (78, true, 2), (80, true, 2), (82, true, 2), (84, true, 1), (85, true, 2), (86, true, 16), (87, true, 4), (88, true, 2), (89, true, 2), (92, false, 16), (94, false, 2), (95, false, 2), (97, true, 38), (100, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse172_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf345 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1064, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse172)
    (cert := [(0, true, 14), (3, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (15, true, 6), (17, true, 14), (19, true, 14), (20, true, 14), (21, true, 2), (22, true, 4), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 14), (27, true, 2), (28, true, 4), (29, true, 140), (30, true, 64), (31, true, 6), (33, true, 14), (34, true, 28), (36, true, 14), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (43, true, 20), (45, true, 14), (47, true, 14), (48, true, 14), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (54, true, 20), (56, true, 14), (57, true, 14), (58, true, 6), (59, true, 28), (63, true, 14), (65, true, 28), (66, true, 6), (67, true, 6), (68, true, 20), (69, true, 6), (70, true, 14), (71, true, 14), (72, true, 154), (73, true, 14), (74, true, 14), (75, true, 78), (76, true, 14), (78, true, 20), (79, true, 6), (81, true, 20), (82, true, 20), (83, true, 3), (84, true, 4), (85, true, 14), (86, true, 64), (87, true, 154), (88, true, 14), (89, true, 14), (90, true, 14), (92, false, 64), (94, false, 140), (95, false, 14), (97, true, 296), (101, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse172_subset r hr


end ProofLab.Erdos1011N41
