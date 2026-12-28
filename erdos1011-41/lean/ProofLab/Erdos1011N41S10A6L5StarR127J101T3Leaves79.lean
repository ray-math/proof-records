import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse79

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf158 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse79)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (6, true, 4), (7, true, 12), (8, true, 92), (9, true, 118), (10, true, 12), (11, true, 14), (12, true, 12), (13, true, 12), (14, true, 24), (16, true, 12), (17, true, 12), (19, true, 12), (20, true, 6), (21, true, 8), (22, true, 12), (23, true, 12), (24, true, 2), (27, true, 12), (28, true, 12), (29, true, 2), (33, true, 24), (34, true, 12), (35, true, 12), (37, true, 24), (39, true, 24), (41, true, 50), (44, true, 106), (45, true, 106), (46, true, 158), (47, true, 550), (48, true, 394), (49, true, 720), (50, true, 24), (51, true, 26), (53, true, 26), (54, true, 26), (55, true, 170), (59, true, 24), (61, true, 24), (62, true, 24), (63, true, 24), (64, true, 50), (65, true, 6), (66, true, 8), (67, true, 12), (68, true, 26), (69, true, 26), (70, true, 24), (71, true, 24), (73, true, 24), (74, true, 24), (75, true, 50), (76, true, 52), (77, true, 24), (79, true, 52), (81, true, 26), (82, true, 52), (83, true, 12), (84, true, 14), (85, true, 24), (86, true, 24), (87, true, 50), (88, true, 24), (89, true, 24), (90, true, 50), (91, true, 24), (93, true, 50), (94, true, 50), (95, true, 12), (96, true, 1), (97, true, 158), (98, true, 12), (99, true, 562), (100, true, 12), (103, false, 106), (104, false, 106), (106, false, 158), (108, false, 550), (110, true, 1114), (111, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse79_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf159 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse79)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (7, true, 20), (9, true, 230), (10, true, 20), (11, true, 30), (13, true, 20), (15, true, 50), (16, true, 10), (17, true, 20), (18, true, 20), (19, true, 24), (20, true, 14), (21, true, 12), (22, true, 24), (23, true, 24), (24, true, 2), (25, true, 4), (26, true, 4), (27, true, 20), (28, true, 20), (29, true, 10), (30, true, 20), (31, true, 10), (32, true, 20), (36, true, 50), (38, true, 50), (40, true, 50), (42, true, 100), (43, true, 980), (44, true, 210), (45, true, 210), (46, true, 280), (49, true, 650), (50, true, 50), (51, true, 50), (52, true, 30), (53, true, 20), (54, true, 50), (56, true, 20), (57, true, 1420), (58, true, 200), (59, true, 50), (60, true, 350), (61, true, 50), (62, true, 50), (63, true, 50), (64, true, 100), (65, true, 10), (66, true, 20), (67, true, 20), (68, true, 50), (69, true, 50), (70, true, 50), (72, true, 50), (73, true, 50), (74, true, 50), (75, true, 100), (76, true, 100), (77, true, 50), (78, true, 100), (80, true, 50), (82, true, 100), (83, true, 20), (84, true, 30), (85, true, 50), (86, true, 50), (87, true, 100), (88, true, 50), (89, true, 50), (90, true, 100), (92, true, 50), (93, true, 100), (94, true, 100), (95, true, 25), (97, true, 300), (98, true, 1000), (100, true, 20), (101, false, 980), (103, false, 210), (104, false, 210), (106, false, 280), (110, true, 650), (111, true, 1640), (112, false, 350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse79_subset r hr


end ProofLab.Erdos1011N41
