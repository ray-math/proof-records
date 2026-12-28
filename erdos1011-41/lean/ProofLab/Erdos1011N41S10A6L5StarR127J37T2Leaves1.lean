import ProofLab.Erdos1011N41S10A6L5StarR127J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(1001, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t2_sparse1)
    (cert := [(2, true, 2), (3, true, 4), (5, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 2), (14, true, 4), (16, true, 2), (17, true, 2), (20, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 2), (34, true, 2), (35, true, 2), (44, true, 2), (45, true, 4), (47, true, 2), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 2), (58, true, 4), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (69, true, 2), (70, true, 4), (71, true, 4), (72, true, 2), (74, true, 1), (75, true, 1), (76, true, 4), (77, true, 2), (78, false, 2), (79, false, 2), (80, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t2_sparse1)
    (cert := [(0, true, 60), (1, true, 120), (2, true, 60), (4, true, 60), (7, true, 120), (8, true, 120), (9, true, 60), (11, true, 120), (12, true, 120), (13, true, 10), (14, true, 30), (15, true, 90), (16, true, 65), (18, true, 55), (19, true, 10), (21, true, 65), (22, true, 18), (23, true, 28), (24, true, 65), (25, true, 65), (26, true, 65), (27, true, 35), (28, true, 30), (29, true, 55), (30, true, 10), (31, true, 10), (32, true, 55), (33, true, 65), (36, true, 65), (37, true, 120), (38, true, 120), (39, true, 120), (40, true, 120), (41, true, 120), (42, true, 120), (43, true, 120), (44, true, 65), (45, true, 120), (46, true, 45), (48, true, 30), (52, true, 46), (57, true, 120), (59, true, 55), (60, true, 20), (61, true, 120), (62, true, 55), (63, true, 20), (64, true, 46), (66, true, 46), (67, true, 120), (68, true, 56), (71, true, 120), (72, true, 45), (73, true, 30), (74, true, 23), (75, true, 42), (76, true, 120), (77, true, 120), (78, false, 46), (79, true, 794)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
