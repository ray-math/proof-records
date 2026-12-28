import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse77

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf154 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse77)
    (cert := [(0, true, 214), (1, true, 13), (2, true, 13), (4, true, 13), (5, true, 13), (6, true, 13), (8, true, 13), (11, true, 117), (12, true, 13), (13, true, 13), (14, true, 13), (15, true, 13), (16, true, 13), (17, true, 6), (18, true, 6), (19, true, 13), (20, true, 13), (21, true, 13), (22, true, 13), (23, true, 13), (24, true, 13), (25, true, 1), (26, true, 5), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 13), (31, true, 1), (32, true, 1), (33, true, 17), (34, true, 214), (35, true, 513), (36, true, 201), (37, true, 104), (38, true, 104), (40, true, 6), (41, true, 26), (43, true, 26), (44, true, 26), (46, true, 91), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 32), (52, true, 13), (53, true, 13), (55, true, 26), (57, true, 26), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 32), (65, true, 52), (67, true, 6), (69, true, 26), (70, true, 26), (72, true, 26), (73, true, 52), (76, true, 13), (78, true, 13), (79, true, 6), (80, true, 6), (81, true, 32), (82, true, 6), (83, true, 6), (84, true, 32), (85, true, 6), (87, true, 32), (88, true, 6), (89, true, 7), (90, true, 201), (92, true, 214), (93, true, 13), (94, true, 13), (95, true, 13), (96, false, 32), (97, true, 727), (98, false, 201), (99, false, 91), (100, false, 104), (101, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse77_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf155 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse77)
    (cert := [(0, true, 82), (1, true, 13), (3, true, 12), (4, true, 13), (5, true, 13), (6, true, 13), (7, true, 13), (8, true, 13), (9, true, 13), (10, true, 13), (11, true, 13), (12, true, 13), (13, true, 1), (14, true, 13), (15, true, 13), (16, true, 13), (19, true, 13), (20, true, 1), (22, true, 14), (23, true, 13), (24, true, 1), (30, true, 13), (31, true, 1), (34, true, 96), (35, true, 95), (36, true, 69), (39, true, 13), (41, true, 14), (42, true, 14), (43, true, 14), (45, true, 14), (46, true, 13), (51, true, 14), (53, true, 14), (54, true, 35), (56, true, 11), (58, true, 3), (63, true, 14), (64, true, 1), (65, true, 12), (66, true, 15), (68, true, 7), (69, true, 21), (71, true, 14), (74, true, 12), (75, true, 16), (76, true, 13), (77, true, 1), (81, true, 14), (84, true, 14), (86, true, 14), (89, true, 7), (90, true, 69), (91, true, 13), (92, true, 82), (94, true, 13), (95, true, 13), (96, false, 14), (97, true, 191), (98, false, 69), (99, false, 13), (101, true, 13), (102, false, 14), (107, false, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse77_subset r hr


end ProofLab.Erdos1011N41
