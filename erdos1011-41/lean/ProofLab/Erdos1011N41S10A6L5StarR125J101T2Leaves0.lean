import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 10), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 66), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 2), (21, true, 4), (22, true, 4), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 154), (37, true, 14), (39, true, 14), (45, true, 14), (48, true, 14), (50, true, 4), (51, true, 10), (58, true, 14), (59, true, 62), (64, true, 4), (65, true, 10), (69, true, 28), (71, true, 14), (75, true, 28), (79, true, 4), (80, true, 2), (81, true, 4), (83, true, 4), (87, true, 14), (89, true, 14), (90, true, 4), (91, true, 10), (92, true, 14), (94, true, 7), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, false, 154), (102, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse0)
    (cert := [(0, true, 260), (1, true, 260), (2, true, 260), (3, true, 260), (4, true, 260), (5, true, 260), (6, true, 260), (8, true, 260), (9, true, 260), (10, true, 260), (12, true, 100), (13, true, 100), (17, true, 182), (20, true, 26), (22, true, 156), (23, true, 40), (24, true, 60), (25, true, 100), (26, true, 100), (27, true, 100), (28, true, 100), (31, true, 200), (32, true, 160), (33, true, 3920), (34, true, 100), (35, true, 104), (36, true, 78), (38, true, 182), (40, true, 100), (41, true, 100), (42, true, 100), (43, true, 100), (44, true, 100), (45, true, 360), (46, true, 130), (47, true, 52), (49, true, 104), (50, true, 78), (52, true, 40), (53, true, 60), (54, true, 100), (55, true, 100), (56, true, 100), (57, true, 100), (58, true, 360), (60, true, 260), (61, true, 260), (62, true, 260), (63, true, 100), (64, true, 182), (66, true, 156), (67, true, 260), (68, true, 26), (70, true, 182), (72, true, 260), (73, true, 78), (74, true, 104), (76, true, 100), (77, true, 100), (78, true, 100), (79, true, 220), (80, true, 20), (81, true, 60), (82, true, 60), (84, true, 100), (85, true, 100), (86, true, 100), (87, true, 360), (88, true, 100), (89, true, 360), (90, true, 60), (91, true, 300), (92, true, 360), (93, true, 11), (94, true, 80), (95, true, 39), (96, true, 260), (97, true, 260), (98, true, 260), (99, true, 260), (100, true, 260), (101, false, 3920), (102, true, 780)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
