import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse17)
    (cert := [(0, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 8), (15, true, 8), (16, true, 13), (18, true, 13), (20, true, 13), (21, true, 8), (22, true, 2), (23, true, 6), (24, true, 8), (25, true, 8), (27, true, 34), (28, true, 26), (29, true, 328), (32, true, 8), (34, true, 13), (35, true, 13), (37, true, 13), (38, true, 26), (39, true, 26), (40, true, 13), (41, true, 26), (42, true, 13), (43, true, 302), (44, true, 276), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 34), (52, true, 13), (53, true, 13), (56, true, 13), (57, true, 26), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 2), (65, true, 18), (66, true, 4), (67, true, 10), (68, true, 13), (71, true, 26), (72, true, 8), (73, true, 13), (75, true, 26), (79, true, 26), (81, true, 13), (83, true, 8), (84, true, 8), (86, true, 34), (87, true, 8), (88, true, 8), (90, true, 12), (91, true, 22), (92, true, 8), (93, true, 34), (95, true, 34), (97, true, 8), (98, true, 5), (99, true, 26), (100, true, 26), (103, true, 26), (105, true, 354), (107, false, 276), (108, false, 26), (109, true, 406)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse17)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 5), (11, true, 4), (12, true, 10), (16, true, 4), (17, true, 4), (19, true, 4), (26, true, 4), (28, true, 4), (29, true, 18), (30, true, 1), (31, true, 5), (33, true, 4), (36, true, 4), (37, true, 4), (44, true, 14), (50, true, 4), (51, true, 4), (54, true, 4), (55, true, 4), (58, true, 4), (59, true, 4), (64, true, 4), (69, true, 4), (70, true, 4), (74, true, 4), (75, true, 1), (76, true, 3), (77, true, 4), (78, true, 4), (80, true, 1), (82, true, 3), (85, true, 4), (89, true, 4), (93, true, 4), (94, true, 4), (96, true, 2), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 22), (107, false, 14), (108, true, 8), (111, false, 4), (112, false, 1), (113, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
