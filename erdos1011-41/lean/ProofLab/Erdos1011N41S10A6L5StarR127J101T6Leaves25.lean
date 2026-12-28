import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse25)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (9, true, 26), (11, true, 26), (12, true, 26), (13, true, 8), (14, true, 8), (15, true, 13), (17, true, 13), (19, true, 13), (20, true, 2), (21, true, 6), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 10), (26, true, 4), (27, true, 2), (28, true, 18), (29, true, 26), (30, true, 26), (31, true, 26), (32, true, 26), (33, true, 26), (34, true, 328), (36, true, 8), (38, true, 13), (39, true, 13), (41, true, 13), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (47, true, 34), (48, true, 13), (50, true, 13), (53, true, 13), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (59, true, 34), (60, true, 13), (61, true, 13), (64, true, 13), (65, true, 8), (66, true, 13), (68, true, 26), (72, true, 26), (73, true, 13), (77, true, 8), (78, true, 8), (79, true, 26), (80, true, 8), (81, true, 8), (82, true, 8), (84, true, 34), (85, true, 8), (87, true, 34), (89, true, 34), (91, true, 8), (92, true, 5), (93, true, 26), (94, true, 26), (95, true, 26), (96, true, 26), (97, true, 26), (99, true, 52), (100, true, 78), (101, false, 328)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse25)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (10, true, 16), (16, true, 13), (17, true, 13), (18, true, 13), (25, true, 16), (29, true, 64), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 16), (35, true, 16), (37, true, 48), (38, true, 13), (39, true, 13), (40, true, 3), (41, true, 10), (46, true, 16), (48, true, 3), (49, true, 10), (50, true, 3), (51, true, 10), (52, true, 13), (58, true, 16), (60, true, 5), (62, true, 6), (63, true, 16), (64, true, 2), (67, true, 29), (69, true, 1), (70, true, 3), (71, true, 6), (73, true, 3), (74, true, 6), (75, true, 20), (76, true, 10), (79, true, 16), (83, true, 16), (86, true, 16), (88, true, 16), (90, true, 5), (92, true, 3), (93, true, 16), (95, true, 16), (96, true, 16), (97, true, 16), (99, true, 32), (100, true, 96), (101, true, 16), (103, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
