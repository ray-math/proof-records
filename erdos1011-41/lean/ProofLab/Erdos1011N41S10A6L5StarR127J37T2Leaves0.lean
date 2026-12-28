import ProofLab.Erdos1011N41S10A6L5StarR127J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t2_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 16), (3, true, 8), (4, true, 16), (5, true, 8), (6, true, 16), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 16), (11, true, 8), (12, true, 20), (13, true, 8), (14, true, 3), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 4), (20, true, 16), (21, true, 16), (22, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 2), (29, true, 3), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 16), (34, true, 9), (35, true, 16), (36, true, 11), (37, true, 6), (38, true, 16), (39, true, 8), (40, true, 11), (41, true, 6), (42, true, 16), (43, true, 8), (52, true, 16), (53, true, 16), (54, true, 4), (55, true, 12), (56, true, 16), (57, true, 16), (58, true, 16), (61, true, 12), (62, true, 6), (63, true, 11), (64, true, 16), (65, true, 8), (66, true, 5), (68, true, 13), (69, true, 16), (70, false, 36), (71, false, 36), (72, false, 36), (73, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 6), (3, true, 3), (4, true, 6), (5, true, 3), (6, true, 6), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 6), (11, true, 3), (15, true, 6), (16, true, 3), (17, true, 3), (18, true, 3), (20, true, 4), (22, true, 3), (23, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 6), (35, true, 3), (36, true, 3), (38, true, 6), (40, true, 3), (42, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 4), (58, true, 6), (59, true, 2), (60, true, 2), (63, true, 3), (64, true, 6), (66, true, 1), (67, true, 2), (69, true, 6), (70, false, 4), (71, false, 4), (72, false, 4), (73, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
