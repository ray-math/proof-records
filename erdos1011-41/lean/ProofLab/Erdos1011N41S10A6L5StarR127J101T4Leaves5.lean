import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse5)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 4), (33, true, 30), (34, true, 2), (36, true, 1), (37, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 4), (50, true, 1), (51, true, 1), (53, true, 1), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 3), (62, true, 2), (64, true, 1), (66, true, 2), (68, true, 2), (69, true, 1), (73, true, 2), (75, true, 2), (76, true, 4), (80, true, 2), (82, true, 2), (83, true, 4), (85, true, 2), (86, true, 4), (88, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, false, 4), (100, false, 30), (101, false, 2), (103, true, 2), (104, true, 2), (105, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse5)
    (cert := [(0, true, 104), (2, true, 104), (3, true, 104), (4, true, 104), (5, true, 104), (7, true, 104), (8, true, 104), (9, true, 208), (10, true, 104), (11, true, 104), (12, true, 104), (13, true, 104), (15, true, 24), (17, true, 24), (18, true, 26), (19, true, 39), (20, true, 65), (21, true, 65), (23, true, 24), (25, true, 24), (27, true, 24), (28, true, 24), (30, true, 80), (31, true, 16), (32, true, 32), (33, true, 1168), (34, true, 24), (35, true, 65), (37, true, 39), (38, true, 26), (39, true, 65), (40, true, 104), (42, true, 24), (44, true, 24), (46, true, 24), (47, true, 24), (49, true, 128), (50, true, 65), (51, true, 65), (52, true, 26), (53, true, 39), (55, true, 24), (56, true, 24), (57, true, 24), (58, true, 24), (59, true, 128), (60, true, 143), (61, true, 26), (63, true, 24), (64, true, 13), (65, true, 78), (66, true, 78), (67, true, 26), (68, true, 104), (70, true, 65), (71, true, 13), (72, true, 13), (74, true, 24), (75, true, 24), (77, true, 56), (78, true, 16), (79, true, 56), (81, true, 24), (82, true, 24), (84, true, 128), (85, true, 24), (86, true, 128), (87, true, 13), (89, true, 24), (90, true, 15), (91, true, 104), (92, true, 104), (93, true, 104), (94, true, 104), (95, true, 104), (96, false, 128), (100, false, 1168), (101, false, 104), (103, true, 104), (104, true, 104), (105, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse5_subset r hr


end ProofLab.Erdos1011N41
