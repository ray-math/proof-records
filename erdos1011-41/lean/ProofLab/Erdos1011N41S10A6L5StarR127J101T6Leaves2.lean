import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(1044, (1 : Int))], some (1 : Int), none⟩, ⟨[(1036, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(1044, (1 : Int))], some (1 : Int), none⟩, ⟨[(1036, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse2)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 7), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 14), (10, true, 7), (11, true, 7), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 4), (19, true, 4), (22, true, 7), (23, true, 7), (25, true, 7), (27, true, 4), (29, true, 4), (32, true, 4), (34, true, 4), (35, true, 2), (36, true, 6), (38, true, 10), (39, true, 38), (41, true, 172), (42, true, 4), (46, true, 7), (47, true, 14), (48, true, 52), (49, true, 14), (50, true, 7), (53, true, 7), (54, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 18), (62, true, 7), (63, true, 7), (64, true, 7), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 18), (71, true, 7), (72, true, 7), (73, true, 7), (76, true, 4), (79, true, 14), (81, true, 7), (83, true, 7), (84, true, 14), (87, true, 4), (89, true, 4), (91, true, 2), (93, true, 16), (94, true, 4), (95, true, 4), (96, true, 18), (97, true, 4), (98, true, 18), (99, true, 18), (101, true, 4), (102, true, 3), (104, true, 14), (105, true, 52), (106, true, 14), (107, true, 14), (108, true, 14), (109, false, 38), (115, false, 172), (126, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(1044, (1 : Int))], some (1 : Int), none⟩, ⟨[(1036, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(1044, (1 : Int))], some (1 : Int), none⟩, ⟨[(1036, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse2)
    (cert := [(1, true, 52), (2, true, 52), (3, true, 52), (5, true, 52), (8, true, 52), (9, true, 52), (10, true, 52), (12, true, 52), (13, true, 52), (14, true, 52), (15, true, 52), (18, true, 8), (20, true, 8), (21, true, 13), (22, true, 26), (24, true, 39), (26, true, 39), (28, true, 8), (30, true, 4), (31, true, 4), (33, true, 8), (34, true, 8), (36, true, 20), (37, true, 40), (40, true, 52), (41, true, 432), (42, true, 8), (43, true, 52), (44, true, 52), (45, true, 26), (46, true, 39), (51, true, 13), (52, true, 26), (53, true, 39), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 60), (60, true, 13), (61, true, 26), (63, true, 39), (64, true, 39), (65, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 60), (72, true, 13), (74, true, 26), (75, true, 52), (77, true, 8), (78, true, 52), (79, true, 13), (80, true, 26), (82, true, 26), (83, true, 52), (84, true, 13), (85, true, 26), (86, true, 8), (88, true, 8), (90, true, 16), (92, true, 44), (94, true, 8), (95, true, 8), (96, true, 60), (97, true, 8), (98, true, 60), (99, true, 60), (100, true, 13), (101, true, 8), (102, true, 5), (103, true, 52), (105, true, 52), (106, true, 52), (107, true, 52), (108, true, 52), (112, false, 52), (115, false, 432), (124, false, 26), (125, true, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
