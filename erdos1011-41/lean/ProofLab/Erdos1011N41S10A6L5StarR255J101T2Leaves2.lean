import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse2)
    (cert := [(0, true, 25), (1, true, 25), (3, true, 19), (5, true, 6), (6, true, 61), (7, true, 25), (8, true, 25), (9, true, 6), (11, true, 25), (12, true, 19), (13, true, 25), (14, true, 25), (15, true, 6), (16, true, 1), (17, true, 25), (18, true, 25), (19, true, 13), (20, true, 13), (21, true, 13), (22, true, 13), (24, true, 13), (25, true, 17), (26, true, 13), (27, true, 25), (28, true, 13), (29, true, 61), (32, true, 13), (33, true, 30), (34, true, 30), (35, true, 13), (36, true, 13), (39, true, 39), (42, true, 39), (43, true, 12), (44, true, 7), (45, true, 7), (46, true, 12), (47, true, 12), (48, true, 15), (49, true, 25), (50, true, 1), (51, true, 5), (52, true, 8), (53, true, 5), (54, true, 17), (55, true, 17), (56, true, 5), (57, true, 12), (58, true, 12), (59, true, 15), (60, true, 26), (63, true, 12), (64, true, 14), (66, true, 13), (69, true, 13), (70, true, 13), (72, true, 30), (73, true, 30), (76, true, 30), (77, true, 19), (78, true, 17), (79, true, 25), (80, true, 30), (81, true, 30), (82, false, 13), (83, false, 13), (84, false, 18), (85, false, 26), (86, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(937, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse2)
    (cert := [(2, true, 18), (3, true, 18), (4, true, 18), (6, true, 40), (9, true, 4), (10, true, 18), (11, true, 18), (12, true, 14), (13, true, 18), (14, true, 18), (15, true, 18), (17, true, 18), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 18), (28, true, 6), (30, true, 34), (31, true, 16), (32, true, 6), (33, true, 18), (34, true, 18), (35, true, 12), (36, true, 6), (37, true, 22), (38, true, 6), (40, true, 18), (41, true, 12), (42, true, 12), (43, true, 6), (45, true, 6), (46, true, 12), (47, true, 12), (49, true, 12), (53, true, 12), (54, true, 12), (55, true, 18), (58, true, 24), (61, true, 12), (62, true, 8), (65, true, 4), (67, true, 6), (68, true, 6), (70, true, 6), (71, true, 3), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 6), (79, true, 18), (80, true, 18), (81, true, 18), (82, false, 12), (83, false, 12), (84, false, 12), (85, false, 12), (86, true, 50), (87, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
