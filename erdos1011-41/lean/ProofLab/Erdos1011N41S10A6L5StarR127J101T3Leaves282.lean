import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse282

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf564 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse282)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 6), (10, true, 6), (11, true, 7), (12, true, 7), (13, true, 7), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (19, true, 20), (20, true, 160), (21, true, 44), (22, true, 6), (23, true, 146), (24, true, 7), (25, true, 30), (27, true, 7), (28, true, 7), (29, true, 14), (30, true, 14), (31, true, 7), (32, true, 14), (33, true, 14), (34, true, 14), (35, true, 6), (36, true, 14), (37, true, 8), (38, true, 183), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 20), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 6), (48, true, 6), (49, true, 4), (50, true, 2), (51, true, 6), (52, true, 4), (53, true, 14), (54, true, 2), (55, true, 14), (56, true, 7), (57, true, 6), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 14), (63, true, 6), (64, true, 6), (66, true, 20), (67, true, 6), (68, true, 6), (71, true, 20), (72, true, 6), (73, true, 20), (74, true, 20), (77, true, 3), (78, true, 4), (79, true, 14), (80, true, 14), (81, true, 14), (84, true, 204), (87, false, 146), (88, true, 28), (89, true, 205), (91, true, 49), (93, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse282_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf565 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse282)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 4), (9, true, 4), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 4), (19, true, 26), (20, true, 170), (21, true, 22), (22, true, 4), (23, true, 148), (24, true, 11), (26, true, 18), (27, true, 11), (28, true, 11), (29, true, 22), (30, true, 22), (31, true, 11), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 4), (36, true, 22), (37, true, 18), (38, true, 159), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 26), (43, true, 11), (44, true, 11), (45, true, 11), (46, true, 4), (47, true, 4), (49, true, 4), (51, true, 4), (52, true, 6), (53, true, 20), (55, true, 22), (56, true, 11), (57, true, 4), (58, true, 11), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 22), (63, true, 4), (65, true, 4), (66, true, 26), (67, true, 4), (69, true, 2), (70, true, 2), (71, true, 26), (72, true, 4), (73, true, 26), (75, true, 6), (76, true, 20), (77, true, 2), (78, true, 9), (79, true, 22), (80, true, 22), (81, true, 22), (84, true, 192), (87, false, 148), (88, true, 44), (89, true, 199), (91, true, 77), (93, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse282_subset r hr


end ProofLab.Erdos1011N41
