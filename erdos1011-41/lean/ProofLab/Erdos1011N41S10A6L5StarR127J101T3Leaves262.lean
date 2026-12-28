import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse262

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf524 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse262)
    (cert := [(0, true, 170), (1, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (8, true, 18), (10, true, 4), (12, true, 2), (13, true, 2), (14, true, 11), (15, true, 11), (16, true, 11), (17, true, 4), (19, true, 4), (21, true, 4), (25, true, 4), (26, true, 6), (27, true, 20), (29, true, 170), (30, true, 148), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 22), (39, true, 4), (40, true, 22), (41, true, 11), (42, true, 22), (43, true, 11), (44, true, 11), (45, true, 22), (46, true, 170), (47, true, 4), (48, true, 4), (49, true, 4), (51, true, 4), (52, true, 26), (53, true, 11), (54, true, 11), (55, true, 11), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 26), (61, true, 22), (62, true, 11), (63, true, 4), (64, true, 11), (65, true, 11), (66, true, 11), (67, true, 11), (68, true, 22), (69, true, 4), (71, true, 4), (72, true, 26), (73, true, 4), (74, true, 4), (75, true, 26), (76, true, 4), (77, true, 26), (78, true, 10), (79, true, 4), (80, true, 12), (81, true, 2), (82, true, 9), (83, true, 148), (84, true, 22), (85, true, 170), (86, true, 22), (87, true, 22), (89, true, 170), (90, true, 44), (91, false, 148), (92, true, 22), (93, true, 44), (94, true, 22), (95, true, 192), (96, true, 22), (99, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse262_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf525 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1285, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse262)
    (cert := [(0, true, 190), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (11, true, 4), (13, true, 4), (14, true, 13), (15, true, 13), (16, true, 13), (18, true, 4), (20, true, 4), (22, true, 2), (23, true, 2), (24, true, 4), (27, true, 24), (28, true, 6), (29, true, 190), (30, true, 164), (31, true, 26), (32, true, 26), (35, true, 26), (36, true, 26), (37, true, 26), (38, true, 26), (39, true, 4), (40, true, 26), (41, true, 13), (43, true, 13), (44, true, 13), (45, true, 26), (46, true, 190), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (52, true, 30), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 30), (61, true, 26), (62, true, 13), (63, true, 4), (64, true, 13), (65, true, 13), (66, true, 13), (67, true, 13), (68, true, 26), (69, true, 4), (70, true, 4), (72, true, 30), (73, true, 4), (74, true, 4), (75, true, 30), (76, true, 4), (77, true, 30), (78, true, 18), (80, true, 12), (81, true, 2), (82, true, 11), (83, true, 190), (85, true, 190), (86, true, 26), (87, true, 26), (88, true, 26), (89, true, 190), (90, true, 52), (91, false, 164), (92, true, 26), (94, true, 26), (95, true, 216), (96, true, 26), (98, true, 52), (99, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse262_subset r hr


end ProofLab.Erdos1011N41
