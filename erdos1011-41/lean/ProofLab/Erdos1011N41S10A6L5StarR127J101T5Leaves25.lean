import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse25)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 8), (15, true, 2), (16, true, 10), (19, true, 7), (21, true, 7), (24, true, 7), (26, true, 10), (27, true, 6), (28, true, 4), (29, true, 6), (30, true, 4), (31, true, 10), (33, true, 4), (34, true, 6), (36, true, 14), (39, true, 70), (40, true, 200), (41, true, 14), (42, true, 14), (43, true, 322), (44, true, 38), (47, true, 10), (48, true, 7), (51, true, 7), (53, true, 7), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 24), (59, true, 7), (61, true, 7), (63, true, 7), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 24), (70, true, 7), (72, true, 14), (74, true, 10), (75, true, 7), (77, true, 14), (79, true, 14), (80, true, 7), (83, true, 10), (84, true, 10), (85, true, 24), (86, true, 10), (87, true, 10), (88, true, 24), (90, true, 10), (92, true, 24), (93, true, 24), (96, true, 3), (97, true, 4), (98, true, 14), (99, true, 84), (100, true, 214), (101, true, 52), (107, false, 70), (109, false, 200), (110, true, 350), (111, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse25)
    (cert := [(0, true, 35), (1, true, 35), (2, true, 35), (3, true, 35), (5, true, 35), (6, true, 35), (7, true, 350), (8, true, 35), (9, true, 35), (10, true, 30), (14, true, 10), (17, true, 10), (18, true, 63), (20, true, 7), (21, true, 35), (22, true, 35), (23, true, 35), (24, true, 35), (25, true, 10), (28, true, 10), (29, true, 10), (31, true, 10), (32, true, 5), (33, true, 35), (34, true, 35), (35, true, 5), (37, true, 315), (38, true, 315), (39, true, 105), (40, true, 445), (41, true, 35), (45, true, 665), (46, true, 585), (47, true, 10), (49, true, 63), (50, true, 7), (52, true, 70), (53, true, 70), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 80), (59, true, 63), (60, true, 7), (62, true, 70), (63, true, 70), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 80), (69, true, 28), (71, true, 56), (72, true, 56), (73, true, 56), (74, true, 10), (76, true, 140), (78, true, 70), (81, true, 140), (82, true, 70), (83, true, 10), (84, true, 10), (85, true, 80), (86, true, 10), (87, true, 10), (88, true, 80), (89, true, 5), (91, true, 5), (92, true, 80), (93, true, 80), (94, true, 10), (95, true, 25), (98, true, 35), (99, true, 140), (100, true, 480), (101, true, 35), (104, false, 315), (105, false, 315), (107, false, 105), (109, false, 445), (110, true, 35), (111, true, 1250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse25_subset r hr


end ProofLab.Erdos1011N41
