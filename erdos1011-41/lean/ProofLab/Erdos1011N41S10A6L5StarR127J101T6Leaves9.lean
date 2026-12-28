import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse9)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 5), (18, true, 2), (19, true, 3), (20, true, 4), (22, true, 4), (24, true, 4), (26, true, 5), (27, true, 5), (28, true, 2), (29, true, 3), (30, true, 5), (31, true, 1), (32, true, 3), (33, true, 3), (34, true, 6), (37, true, 8), (38, true, 180), (39, true, 118), (40, true, 54), (43, true, 5), (44, true, 4), (46, true, 4), (48, true, 4), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 13), (55, true, 4), (59, true, 4), (60, true, 4), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 13), (68, true, 4), (71, true, 4), (72, true, 4), (73, true, 5), (74, true, 8), (76, true, 4), (79, true, 4), (80, true, 8), (83, true, 5), (84, true, 5), (85, true, 13), (86, true, 5), (87, true, 5), (88, true, 13), (89, true, 5), (92, true, 13), (93, true, 13), (95, true, 1), (96, true, 3), (97, true, 8), (98, true, 8), (99, true, 118), (100, true, 62), (106, true, 188), (107, false, 118), (108, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse9)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (5, true, 5), (7, true, 5), (9, true, 45), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (20, true, 9), (21, true, 1), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (33, true, 5), (34, true, 5), (35, true, 40), (36, true, 40), (37, true, 5), (39, true, 45), (41, true, 85), (42, true, 50), (44, true, 9), (45, true, 1), (47, true, 10), (49, true, 10), (54, true, 10), (56, true, 1), (57, true, 9), (58, true, 10), (61, true, 10), (66, true, 10), (67, true, 4), (69, true, 7), (70, true, 8), (71, true, 9), (75, true, 20), (77, true, 5), (78, true, 5), (80, true, 20), (81, true, 5), (82, true, 5), (85, true, 10), (88, true, 10), (90, true, 5), (91, true, 5), (93, true, 10), (94, true, 5), (97, true, 5), (98, true, 5), (99, true, 45), (100, true, 5), (103, false, 40), (104, false, 40), (106, true, 5), (107, false, 45), (108, true, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
