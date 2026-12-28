import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(916, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse20)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 4), (9, true, 8), (12, true, 12), (13, true, 11), (14, true, 11), (15, true, 11), (17, true, 8), (18, true, 4), (19, true, 2), (20, true, 10), (22, true, 12), (23, true, 12), (25, true, 22), (28, true, 12), (29, true, 268), (31, true, 22), (32, true, 290), (33, true, 22), (34, true, 12), (35, true, 11), (37, true, 11), (38, true, 11), (39, true, 22), (40, true, 12), (41, true, 12), (43, true, 12), (44, true, 12), (45, true, 34), (47, true, 11), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 11), (53, true, 11), (54, true, 22), (55, true, 11), (57, true, 12), (58, true, 22), (59, true, 12), (60, true, 12), (62, true, 12), (63, true, 34), (64, true, 11), (66, true, 22), (67, true, 12), (68, true, 11), (70, true, 22), (71, true, 22), (73, true, 11), (75, true, 2), (76, true, 10), (77, true, 12), (78, true, 34), (80, true, 2), (81, true, 10), (82, true, 12), (83, true, 34), (93, true, 34), (94, true, 1), (95, true, 10), (98, true, 22), (99, true, 290), (100, true, 22), (101, true, 22), (102, false, 34), (103, false, 268), (109, true, 22), (110, true, 312), (111, false, 12), (112, true, 22), (113, true, 66), (115, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse20)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 8), (10, true, 2), (11, true, 6), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 4), (18, true, 4), (20, true, 8), (21, true, 8), (24, true, 8), (26, true, 20), (27, true, 10), (30, true, 208), (31, true, 22), (34, true, 8), (36, true, 11), (37, true, 11), (38, true, 11), (40, true, 8), (41, true, 8), (42, true, 2), (43, true, 6), (44, true, 8), (45, true, 30), (46, true, 11), (48, true, 11), (56, true, 11), (57, true, 8), (59, true, 8), (61, true, 8), (62, true, 8), (63, true, 30), (64, true, 22), (65, true, 11), (67, true, 8), (68, true, 11), (69, true, 22), (71, true, 22), (72, true, 11), (74, true, 8), (77, true, 8), (78, true, 30), (79, true, 8), (82, true, 8), (83, true, 30), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 22), (89, true, 230), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 30), (95, true, 8), (96, true, 3), (97, true, 22), (98, true, 22), (100, true, 230), (101, true, 22), (102, false, 30), (105, false, 208), (109, true, 22), (111, true, 398)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse20_subset r hr


end ProofLab.Erdos1011N41
