import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse263

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf526 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse263)
    (cert := [(0, true, 6), (1, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 1), (16, true, 1), (17, true, 1), (26, true, 2), (27, true, 6), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 6), (50, true, 2), (51, true, 1), (53, true, 1), (55, true, 1), (64, true, 2), (65, true, 2), (66, true, 1), (69, true, 1), (70, true, 2), (73, true, 1), (74, true, 2), (79, true, 2), (82, true, 2), (84, true, 2), (86, true, 2), (89, true, 1), (90, true, 4), (91, true, 2), (92, true, 6), (93, true, 2), (94, true, 2), (96, true, 6), (97, true, 6), (98, true, 2), (99, false, 4), (101, true, 4), (102, true, 2), (103, true, 8), (104, true, 6), (108, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse263_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf527 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse263)
    (cert := [(0, true, 460), (1, true, 26), (2, true, 26), (3, true, 26), (5, true, 26), (6, true, 26), (8, true, 26), (9, true, 26), (10, true, 18), (11, true, 4), (13, true, 22), (15, true, 26), (16, true, 26), (18, true, 26), (19, true, 8), (20, true, 14), (21, true, 22), (22, true, 22), (23, true, 22), (24, true, 4), (25, true, 44), (27, true, 486), (28, true, 694), (29, true, 460), (30, true, 26), (31, true, 26), (33, true, 26), (34, true, 26), (36, true, 26), (37, true, 26), (38, true, 26), (39, true, 22), (40, true, 26), (41, true, 26), (42, true, 26), (43, true, 26), (44, true, 26), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 48), (52, true, 26), (54, true, 26), (56, true, 26), (57, true, 208), (58, true, 22), (59, true, 22), (60, true, 22), (61, true, 18), (62, true, 4), (63, true, 48), (65, true, 26), (67, true, 26), (68, true, 22), (71, true, 52), (72, true, 26), (74, true, 52), (75, true, 26), (76, true, 22), (77, true, 4), (78, true, 18), (79, true, 48), (80, true, 22), (81, true, 22), (82, true, 48), (83, true, 22), (85, true, 48), (86, true, 48), (87, true, 9), (88, true, 4), (90, true, 460), (91, true, 26), (92, true, 486), (94, true, 26), (95, true, 26), (97, true, 1180), (98, true, 26), (99, false, 460), (101, true, 26), (102, true, 26), (103, true, 26), (104, true, 52), (106, true, 78), (109, false, 208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse263_subset r hr


end ProofLab.Erdos1011N41
