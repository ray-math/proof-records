import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse209

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf418 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse209)
    (cert := [(1, true, 4), (2, true, 4), (3, true, 6), (5, true, 6), (7, true, 2), (8, true, 6), (9, true, 6), (12, true, 4), (13, true, 6), (15, true, 6), (16, true, 3), (18, true, 3), (20, true, 3), (21, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (28, true, 12), (30, true, 6), (31, true, 6), (32, true, 118), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 60), (37, true, 2), (38, true, 1), (39, true, 48), (40, true, 3), (41, true, 3), (43, true, 2), (49, true, 6), (50, true, 4), (51, true, 6), (52, true, 6), (53, true, 12), (54, true, 3), (55, true, 3), (57, true, 3), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 54), (63, true, 6), (65, true, 6), (66, true, 128), (67, true, 6), (68, true, 12), (69, true, 3), (70, true, 6), (72, true, 6), (73, true, 3), (74, true, 3), (76, true, 3), (77, true, 1), (79, true, 8), (81, true, 6), (82, true, 6), (84, true, 12), (85, true, 6), (86, true, 6), (88, true, 12), (89, true, 2), (90, true, 4), (91, true, 12), (92, true, 12), (94, true, 3), (95, true, 2), (96, true, 124), (97, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (102, false, 118), (104, true, 6), (105, false, 6), (106, true, 200), (108, true, 6), (109, false, 48), (110, true, 12), (111, false, 4), (112, false, 2), (113, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse209_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf419 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse209)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (32, true, 38), (35, true, 2), (37, true, 1), (40, true, 1), (42, true, 1), (44, true, 2), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 17), (49, true, 2), (50, true, 16), (51, true, 2), (52, true, 2), (53, true, 4), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 56), (67, true, 1), (68, true, 4), (70, true, 2), (71, true, 1), (72, true, 2), (73, true, 1), (74, true, 1), (75, true, 1), (78, true, 1), (80, true, 2), (81, true, 2), (83, true, 2), (84, true, 4), (85, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (91, true, 4), (93, true, 4), (94, true, 1), (96, true, 40), (97, true, 2), (99, true, 2), (102, false, 38), (105, false, 2), (106, true, 65), (111, false, 16), (112, true, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse209_subset r hr


end ProofLab.Erdos1011N41
