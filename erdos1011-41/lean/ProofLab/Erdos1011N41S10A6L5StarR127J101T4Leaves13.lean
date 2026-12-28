import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse13)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 270), (9, true, 30), (10, true, 30), (15, true, 10), (18, true, 10), (19, true, 54), (21, true, 6), (22, true, 30), (23, true, 30), (25, true, 30), (26, true, 30), (27, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (36, true, 30), (37, true, 30), (38, true, 10), (39, true, 420), (40, true, 240), (44, true, 240), (46, true, 930), (47, true, 10), (48, true, 54), (49, true, 6), (50, true, 60), (52, true, 60), (53, true, 30), (54, true, 30), (55, true, 10), (56, true, 10), (57, true, 10), (59, true, 10), (60, true, 70), (61, true, 54), (62, true, 6), (64, true, 60), (65, true, 60), (66, true, 10), (67, true, 10), (69, true, 10), (70, true, 10), (71, true, 70), (72, true, 24), (74, true, 48), (75, true, 48), (76, true, 48), (77, true, 10), (79, true, 120), (82, true, 30), (83, true, 30), (86, true, 120), (87, true, 30), (88, true, 30), (89, true, 10), (91, true, 10), (92, true, 70), (93, true, 10), (94, true, 10), (95, true, 70), (97, true, 10), (98, true, 70), (99, true, 5), (100, true, 25), (103, true, 30), (105, true, 450), (106, true, 30), (109, false, 70), (112, false, 420), (115, false, 240), (116, false, 240), (117, true, 930), (118, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse13)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 8), (16, true, 14), (17, true, 8), (20, true, 7), (24, true, 7), (26, true, 7), (28, true, 8), (29, true, 2), (30, true, 6), (32, true, 2), (33, true, 6), (34, true, 8), (35, true, 2), (36, true, 6), (37, true, 14), (39, true, 176), (41, true, 14), (42, true, 14), (43, true, 230), (45, true, 40), (47, true, 8), (48, true, 7), (51, true, 7), (52, true, 7), (55, true, 8), (56, true, 8), (57, true, 6), (58, true, 2), (59, true, 8), (60, true, 22), (61, true, 7), (63, true, 7), (65, true, 7), (66, true, 8), (67, true, 8), (68, true, 8), (70, true, 8), (71, true, 22), (73, true, 7), (75, true, 7), (76, true, 7), (77, true, 8), (78, true, 7), (80, true, 7), (81, true, 7), (84, true, 14), (85, true, 7), (90, true, 8), (91, true, 8), (92, true, 22), (93, true, 8), (94, true, 8), (95, true, 22), (96, true, 8), (98, true, 22), (101, true, 1), (102, true, 6), (103, true, 14), (104, true, 14), (105, true, 190), (106, true, 54), (107, true, 28), (108, true, 14), (109, false, 22), (112, false, 176), (114, false, 28), (116, true, 258), (117, false, 40), (118, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse13_subset r hr


end ProofLab.Erdos1011N41
