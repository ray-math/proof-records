import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse336

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf672 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse336)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 10), (11, true, 2), (12, true, 2), (14, true, 1), (17, true, 1), (18, true, 1), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 2), (27, true, 52), (28, true, 2), (29, true, 2), (30, true, 20), (34, true, 2), (35, true, 62), (36, true, 10), (38, true, 1), (39, true, 1), (40, true, 1), (42, true, 50), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (50, true, 8), (53, true, 1), (55, true, 1), (56, true, 1), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 4), (66, true, 1), (67, true, 2), (69, true, 2), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (76, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (81, true, 4), (82, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (91, true, 2), (93, true, 20), (95, true, 54), (96, true, 62), (97, false, 10), (98, false, 50), (99, true, 2), (100, true, 4), (104, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse336_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf673 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse336)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (27, true, 30), (28, true, 2), (29, true, 2), (30, true, 22), (31, true, 12), (32, true, 2), (33, true, 2), (35, true, 52), (36, true, 20), (37, true, 1), (39, true, 1), (41, true, 1), (42, true, 30), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (51, true, 2), (52, true, 12), (53, true, 1), (54, true, 10), (55, true, 1), (56, true, 1), (57, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 4), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 2), (71, true, 1), (72, true, 2), (73, true, 2), (74, true, 1), (75, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (81, true, 4), (82, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (93, true, 22), (94, true, 14), (95, true, 30), (96, true, 52), (97, false, 20), (98, false, 30), (99, true, 2), (100, true, 4), (104, true, 14), (105, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse336_subset r hr


end ProofLab.Erdos1011N41
