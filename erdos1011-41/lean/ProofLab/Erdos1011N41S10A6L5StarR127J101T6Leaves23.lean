import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse23)
    (cert := [(0, true, 263), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 13), (5, true, 26), (7, true, 26), (8, true, 26), (9, true, 8), (10, true, 8), (11, true, 13), (12, true, 13), (13, true, 13), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 10), (19, true, 18), (20, true, 6), (21, true, 263), (22, true, 237), (24, true, 8), (25, true, 13), (26, true, 13), (28, true, 26), (29, true, 26), (30, true, 26), (31, true, 263), (32, true, 26), (33, true, 8), (34, true, 26), (35, true, 26), (36, true, 8), (37, true, 8), (38, true, 8), (40, true, 34), (41, true, 13), (43, true, 13), (44, true, 13), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 34), (52, true, 26), (54, true, 13), (55, true, 8), (56, true, 26), (57, true, 13), (60, true, 26), (62, true, 13), (64, true, 8), (65, true, 8), (67, true, 34), (69, true, 8), (70, true, 4), (71, true, 4), (74, true, 34), (77, true, 8), (78, true, 34), (80, true, 18), (81, true, 2), (82, true, 14), (84, true, 8), (85, true, 5), (87, true, 237), (88, true, 263), (89, true, 26), (90, true, 26), (91, true, 26), (92, true, 263), (94, true, 315), (97, true, 52), (99, true, 39), (100, false, 237)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse23)
    (cert := [(0, true, 182), (1, true, 182), (2, true, 182), (3, true, 182), (5, true, 168), (6, true, 14), (7, true, 182), (8, true, 182), (11, true, 98), (12, true, 98), (13, true, 98), (20, true, 156), (21, true, 182), (23, true, 182), (25, true, 98), (26, true, 84), (27, true, 14), (28, true, 182), (29, true, 182), (30, true, 182), (31, true, 182), (32, true, 182), (34, true, 182), (35, true, 182), (39, true, 156), (41, true, 14), (42, true, 84), (43, true, 98), (44, true, 98), (50, true, 26), (51, true, 130), (52, true, 182), (53, true, 56), (54, true, 42), (56, true, 182), (57, true, 70), (58, true, 28), (59, true, 14), (60, true, 182), (61, true, 14), (62, true, 84), (63, true, 14), (66, true, 130), (68, true, 26), (72, true, 26), (73, true, 52), (75, true, 26), (76, true, 52), (79, true, 156), (80, true, 156), (83, true, 7), (85, true, 71), (86, true, 13), (88, true, 182), (89, true, 182), (90, true, 182), (91, true, 182), (92, true, 182), (94, true, 546), (97, true, 364), (99, true, 266), (100, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
