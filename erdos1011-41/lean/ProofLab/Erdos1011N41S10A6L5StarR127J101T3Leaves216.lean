import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse216

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf432 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse216)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 10), (3, true, 4), (4, true, 12), (6, true, 12), (7, true, 8), (8, true, 12), (9, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 2), (18, true, 2), (19, true, 4), (20, true, 8), (23, true, 12), (24, true, 12), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 8), (31, true, 6), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 102), (37, true, 2), (38, true, 29), (41, true, 12), (44, true, 12), (45, true, 12), (46, true, 5), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 14), (52, true, 12), (55, true, 12), (56, true, 12), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 14), (63, true, 7), (65, true, 17), (67, true, 2), (68, true, 12), (69, true, 12), (70, true, 12), (73, true, 24), (75, true, 12), (76, true, 2), (77, true, 2), (79, true, 4), (80, true, 10), (81, true, 2), (82, true, 2), (83, true, 14), (84, true, 2), (85, true, 14), (86, true, 14), (87, true, 1), (88, true, 5), (89, true, 12), (90, true, 12), (91, true, 12), (92, true, 12), (97, true, 17), (98, true, 36), (99, false, 102), (100, true, 12), (102, false, 41)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse216_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf433 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1446, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1446, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse216)
    (cert := [(0, true, 2), (1, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (21, true, 2), (22, true, 2), (25, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 10), (39, true, 2), (40, true, 1), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (51, true, 2), (53, true, 2), (54, true, 5), (57, true, 2), (62, true, 2), (64, true, 2), (65, true, 1), (66, true, 1), (69, true, 4), (71, true, 1), (72, true, 1), (74, true, 4), (75, true, 2), (78, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (88, true, 1), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 4), (97, true, 4), (98, true, 6), (99, false, 10), (102, true, 1), (103, false, 4), (105, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse216_subset r hr


end ProofLab.Erdos1011N41
