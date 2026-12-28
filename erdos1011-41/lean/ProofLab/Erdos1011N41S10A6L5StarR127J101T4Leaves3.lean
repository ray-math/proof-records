import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 96), (2, true, 96), (4, true, 96), (5, true, 96), (7, true, 96), (8, true, 96), (10, true, 96), (12, true, 96), (13, true, 176), (14, true, 96), (15, true, 96), (16, true, 80), (17, true, 96), (19, true, 16), (21, true, 16), (22, true, 53), (25, true, 53), (26, true, 53), (29, true, 16), (31, true, 16), (33, true, 16), (34, true, 16), (36, true, 64), (37, true, 48), (38, true, 1072), (39, true, 16), (40, true, 43), (41, true, 10), (42, true, 23), (43, true, 30), (45, true, 53), (46, true, 80), (48, true, 16), (50, true, 16), (52, true, 16), (53, true, 16), (55, true, 112), (57, true, 53), (59, true, 53), (60, true, 53), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 112), (67, true, 96), (68, true, 53), (70, true, 16), (71, true, 73), (72, true, 33), (73, true, 43), (75, true, 10), (76, true, 43), (77, true, 33), (78, true, 30), (79, true, 43), (80, true, 10), (82, true, 16), (84, true, 16), (86, true, 48), (87, true, 64), (89, true, 16), (90, true, 16), (92, true, 112), (93, true, 16), (94, true, 112), (95, true, 5), (96, true, 8), (97, true, 35), (99, true, 96), (100, true, 96), (101, true, 96), (102, true, 96), (103, false, 112), (107, false, 1072), (108, false, 80), (111, true, 96), (112, true, 96), (113, true, 96), (114, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 4), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (23, true, 1), (24, true, 1), (27, true, 1), (28, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (35, true, 4), (38, true, 30), (39, true, 2), (41, true, 1), (42, true, 1), (44, true, 1), (46, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 4), (56, true, 1), (58, true, 1), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (68, true, 3), (69, true, 2), (72, true, 1), (74, true, 2), (76, true, 2), (77, true, 1), (81, true, 2), (83, true, 2), (85, true, 4), (88, true, 2), (90, true, 2), (91, true, 4), (93, true, 2), (94, true, 4), (96, true, 1), (98, true, 2), (99, true, 2), (101, true, 2), (102, true, 2), (103, false, 4), (107, false, 30), (108, false, 2), (110, true, 2), (112, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse3_subset r hr


end ProofLab.Erdos1011N41
