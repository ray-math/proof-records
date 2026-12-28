import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse5)
    (cert := [(0, true, 36), (1, true, 5), (2, true, 5), (3, true, 6), (4, true, 3), (5, true, 6), (6, true, 6), (7, true, 1), (10, true, 3), (11, true, 2), (12, true, 6), (13, true, 6), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 6), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 6), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 30), (29, true, 6), (30, true, 1), (32, true, 1), (33, true, 4), (34, true, 3), (35, true, 3), (36, true, 4), (38, true, 2), (39, true, 2), (40, true, 5), (42, true, 2), (43, true, 30), (51, true, 36), (52, true, 36), (53, true, 36), (54, true, 36), (55, true, 2), (56, true, 6), (57, true, 36), (58, true, 6), (59, true, 6), (60, true, 12), (62, true, 1), (63, true, 1), (64, true, 2), (65, true, 5), (66, true, 1), (68, true, 1), (69, true, 2), (71, true, 1), (73, true, 2), (74, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (83, true, 2), (85, true, 36), (86, true, 6), (87, true, 30), (89, true, 6), (90, true, 1), (93, true, 30), (95, false, 36), (96, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse5)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (18, true, 8), (19, true, 8), (20, true, 8), (22, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (28, true, 18), (30, true, 8), (31, true, 36), (33, true, 10), (34, true, 16), (35, true, 10), (36, true, 10), (37, true, 6), (38, true, 16), (39, true, 10), (40, true, 10), (41, true, 6), (42, true, 16), (44, true, 18), (45, true, 18), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 18), (50, true, 6), (61, true, 18), (65, true, 26), (67, true, 14), (68, true, 2), (69, true, 8), (70, true, 8), (72, true, 8), (73, true, 16), (74, true, 2), (75, true, 2), (76, true, 4), (82, true, 8), (84, true, 1), (85, true, 18), (86, true, 18), (87, true, 18), (88, true, 18), (89, true, 18), (94, true, 18), (95, true, 114), (97, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
