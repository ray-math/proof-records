import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse46)
    (cert := [(0, true, 20), (1, true, 2), (2, true, 2), (3, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (30, true, 4), (31, true, 20), (32, true, 20), (33, true, 18), (34, true, 46), (35, true, 2), (37, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 46), (43, true, 2), (44, true, 44), (49, true, 2), (51, true, 2), (53, true, 2), (55, true, 4), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 4), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 2), (78, true, 2), (80, true, 4), (82, true, 2), (83, true, 2), (86, true, 4), (87, true, 2), (90, true, 4), (94, true, 4), (95, true, 1), (98, true, 18), (99, true, 2), (100, true, 20), (101, true, 2), (102, true, 2), (104, true, 40), (106, false, 18), (107, true, 46), (109, true, 48), (110, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse46)
    (cert := [(0, true, 302), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (14, true, 8), (16, true, 8), (17, true, 13), (18, true, 13), (19, true, 13), (20, true, 8), (21, true, 8), (23, true, 8), (25, true, 8), (27, true, 10), (28, true, 18), (29, true, 6), (31, true, 302), (32, true, 302), (33, true, 276), (35, true, 8), (36, true, 13), (38, true, 13), (40, true, 13), (41, true, 26), (43, true, 8), (45, true, 26), (46, true, 26), (47, true, 26), (48, true, 8), (50, true, 8), (52, true, 8), (54, true, 34), (56, true, 13), (58, true, 13), (59, true, 13), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 6), (64, true, 2), (65, true, 34), (66, true, 13), (67, true, 13), (68, true, 13), (69, true, 8), (70, true, 13), (72, true, 26), (73, true, 13), (74, true, 13), (75, true, 13), (77, true, 8), (79, true, 8), (80, true, 34), (81, true, 8), (84, true, 8), (85, true, 34), (88, true, 8), (89, true, 34), (91, true, 4), (92, true, 4), (93, true, 26), (96, true, 8), (97, true, 5), (98, true, 276), (100, true, 302), (101, true, 26), (102, true, 26), (103, true, 26), (104, true, 604), (106, false, 276), (109, true, 26), (110, true, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse46_subset r hr


end ProofLab.Erdos1011N41
