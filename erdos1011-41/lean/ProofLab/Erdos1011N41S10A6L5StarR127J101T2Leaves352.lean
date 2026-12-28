import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse352

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf704 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse352)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 72), (3, true, 24), (5, true, 24), (6, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 2), (14, true, 2), (15, true, 24), (18, true, 24), (20, true, 24), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 26), (28, true, 24), (29, true, 24), (32, true, 220), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 2), (39, true, 270), (40, true, 198), (41, true, 24), (42, true, 24), (44, true, 24), (46, true, 24), (47, true, 24), (48, true, 2), (49, true, 24), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 26), (54, true, 24), (55, true, 24), (56, true, 24), (58, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (66, true, 6), (67, true, 20), (68, true, 48), (73, true, 2), (75, true, 24), (76, true, 24), (77, true, 24), (80, true, 48), (81, true, 2), (83, true, 2), (84, true, 26), (85, true, 2), (87, true, 2), (88, true, 26), (89, true, 2), (90, true, 26), (91, true, 22), (92, true, 4), (94, true, 1), (95, true, 11), (96, true, 24), (98, true, 24), (99, true, 24), (100, true, 24), (103, true, 220), (104, true, 48), (106, true, 270), (107, false, 198), (108, true, 48), (109, false, 24), (111, true, 48), (113, true, 24), (114, true, 24), (115, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse352_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf705 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse352)
    (cert := [(4, true, 8), (6, true, 32), (7, true, 8), (9, true, 32), (10, true, 8), (11, true, 8), (12, true, 2), (13, true, 2), (16, true, 8), (17, true, 8), (19, true, 8), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 10), (27, true, 6), (28, true, 32), (30, true, 24), (31, true, 24), (32, true, 70), (33, true, 8), (36, true, 56), (38, true, 2), (39, true, 94), (40, true, 62), (41, true, 8), (43, true, 8), (44, true, 8), (45, true, 24), (46, true, 8), (47, true, 56), (48, true, 2), (49, true, 8), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 10), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 2), (59, true, 2), (61, true, 2), (64, true, 2), (65, true, 4), (66, true, 6), (69, true, 32), (70, true, 8), (71, true, 40), (72, true, 8), (73, true, 2), (74, true, 16), (78, true, 8), (79, true, 16), (81, true, 2), (82, true, 2), (84, true, 10), (85, true, 2), (86, true, 2), (88, true, 10), (89, true, 2), (90, true, 10), (91, true, 4), (93, true, 6), (94, true, 1), (95, true, 3), (96, true, 8), (97, true, 8), (98, true, 8), (100, true, 8), (101, true, 8), (103, true, 78), (105, true, 6), (106, true, 94), (107, false, 62), (108, true, 64), (109, false, 8), (110, false, 24), (111, true, 32), (113, true, 8), (114, true, 56), (115, true, 72), (116, false, 24), (117, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse352_subset r hr


end ProofLab.Erdos1011N41
