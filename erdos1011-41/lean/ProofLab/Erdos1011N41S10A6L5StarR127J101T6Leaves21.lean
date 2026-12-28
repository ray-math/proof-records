import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse21)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 13), (4, true, 13), (5, true, 13), (7, true, 13), (8, true, 26), (9, true, 26), (10, true, 13), (11, true, 13), (13, true, 26), (15, true, 26), (16, true, 4), (17, true, 6), (18, true, 10), (19, true, 13), (21, true, 13), (23, true, 13), (24, true, 6), (25, true, 4), (26, true, 10), (28, true, 10), (29, true, 10), (30, true, 12), (31, true, 8), (33, true, 16), (34, true, 26), (35, true, 26), (36, true, 332), (39, true, 10), (40, true, 13), (41, true, 13), (44, true, 13), (45, true, 26), (46, true, 26), (48, true, 10), (51, true, 10), (53, true, 10), (55, true, 10), (57, true, 36), (59, true, 13), (60, true, 13), (62, true, 13), (63, true, 6), (64, true, 4), (66, true, 10), (69, true, 10), (71, true, 10), (74, true, 36), (75, true, 13), (76, true, 26), (79, true, 10), (81, true, 13), (82, true, 13), (83, true, 13), (84, true, 26), (85, true, 13), (88, true, 10), (89, true, 10), (90, true, 26), (91, true, 10), (94, true, 10), (96, true, 10), (98, true, 36), (100, true, 10), (102, true, 36), (104, true, 36), (105, true, 10), (106, true, 3), (107, true, 26), (108, true, 26), (109, true, 26), (110, true, 26), (111, true, 52), (113, true, 52), (114, false, 332)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse21)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 26), (6, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (12, true, 26), (14, true, 26), (17, true, 8), (18, true, 8), (20, true, 13), (21, true, 13), (22, true, 13), (25, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (32, true, 34), (34, true, 26), (35, true, 26), (37, true, 328), (38, true, 8), (40, true, 13), (42, true, 13), (43, true, 13), (45, true, 26), (46, true, 328), (47, true, 4), (48, true, 4), (49, true, 302), (50, true, 8), (52, true, 8), (54, true, 8), (56, true, 34), (58, true, 13), (60, true, 13), (61, true, 13), (64, true, 8), (65, true, 8), (67, true, 6), (68, true, 2), (70, true, 8), (72, true, 26), (73, true, 8), (77, true, 13), (78, true, 26), (80, true, 8), (81, true, 26), (82, true, 13), (85, true, 13), (86, true, 26), (87, true, 8), (89, true, 8), (90, true, 14), (91, true, 18), (92, true, 2), (93, true, 8), (95, true, 8), (97, true, 34), (99, true, 8), (101, true, 34), (103, true, 34), (105, true, 8), (106, true, 5), (107, true, 26), (108, true, 26), (109, true, 26), (110, true, 26), (111, true, 52), (113, true, 354), (114, true, 328), (116, false, 302)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
