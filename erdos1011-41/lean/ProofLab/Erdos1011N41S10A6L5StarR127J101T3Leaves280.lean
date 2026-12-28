import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse280

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf560 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse280)
    (cert := [(1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 4), (9, true, 4), (11, true, 11), (13, true, 11), (15, true, 11), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 4), (21, true, 26), (22, true, 170), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (29, true, 4), (30, true, 148), (32, true, 11), (34, true, 22), (35, true, 11), (36, true, 11), (37, true, 22), (39, true, 4), (40, true, 18), (41, true, 18), (42, true, 170), (43, true, 4), (44, true, 4), (46, true, 4), (47, true, 26), (48, true, 11), (50, true, 11), (51, true, 11), (53, true, 4), (54, true, 4), (56, true, 4), (58, true, 4), (59, true, 18), (61, true, 2), (62, true, 6), (63, true, 11), (64, true, 22), (66, true, 4), (67, true, 11), (68, true, 22), (70, true, 11), (72, true, 11), (73, true, 11), (74, true, 4), (76, true, 4), (77, true, 26), (78, true, 4), (80, true, 4), (81, true, 26), (83, true, 4), (84, true, 26), (86, true, 6), (87, true, 20), (89, true, 4), (90, true, 7), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (97, true, 44), (98, true, 214), (101, false, 148), (102, true, 22), (103, true, 206), (107, true, 22), (108, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse280_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf561 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse280)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 6), (10, true, 6), (11, true, 7), (12, true, 7), (14, true, 7), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (21, true, 20), (22, true, 160), (23, true, 44), (25, true, 14), (26, true, 14), (28, true, 14), (29, true, 6), (30, true, 146), (31, true, 7), (33, true, 30), (35, true, 7), (36, true, 7), (37, true, 14), (38, true, 14), (39, true, 6), (40, true, 14), (41, true, 8), (42, true, 190), (43, true, 6), (44, true, 6), (45, true, 6), (47, true, 20), (48, true, 7), (49, true, 7), (51, true, 7), (52, true, 6), (54, true, 6), (55, true, 4), (56, true, 2), (57, true, 6), (59, true, 4), (60, true, 14), (61, true, 2), (64, true, 14), (65, true, 7), (66, true, 6), (67, true, 7), (69, true, 14), (71, true, 7), (73, true, 14), (74, true, 6), (75, true, 6), (77, true, 20), (78, true, 6), (79, true, 6), (81, true, 20), (82, true, 6), (84, true, 20), (85, true, 20), (88, true, 3), (90, true, 4), (91, true, 14), (92, true, 14), (93, true, 14), (94, true, 14), (97, true, 28), (98, true, 204), (101, false, 146), (102, true, 28), (103, true, 212), (104, true, 14), (107, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse280_subset r hr


end ProofLab.Erdos1011N41
