import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse46)
    (cert := [(0, true, 12), (3, true, 5), (4, true, 12), (5, true, 12), (6, true, 5), (7, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 2), (15, true, 2), (16, true, 12), (17, true, 12), (18, true, 12), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 10), (26, true, 4), (27, true, 24), (28, true, 12), (29, true, 12), (33, true, 12), (34, true, 102), (35, true, 2), (36, true, 12), (37, true, 29), (38, true, 12), (41, true, 12), (42, true, 12), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 14), (48, true, 7), (49, true, 5), (50, true, 12), (52, true, 12), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 29), (61, true, 24), (62, true, 2), (64, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (70, true, 12), (73, true, 12), (74, true, 2), (75, true, 2), (77, true, 3), (78, true, 11), (79, true, 2), (80, true, 2), (81, true, 14), (82, true, 2), (84, true, 14), (85, true, 14), (86, true, 2), (87, true, 4), (88, true, 12), (89, true, 12), (90, true, 12), (91, true, 12), (92, true, 12), (94, false, 102), (95, true, 29), (96, true, 12), (98, false, 12), (99, false, 41), (100, true, 24), (101, true, 24), (103, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse46)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (24, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 14), (34, true, 8), (37, true, 12), (39, true, 2), (40, true, 2), (42, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (58, true, 2), (59, true, 10), (60, true, 4), (63, true, 2), (65, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (76, true, 2), (81, true, 2), (83, true, 2), (85, true, 2), (87, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, false, 8), (95, true, 10), (96, true, 2), (99, false, 14), (101, true, 6), (102, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse46_subset r hr


end ProofLab.Erdos1011N41
