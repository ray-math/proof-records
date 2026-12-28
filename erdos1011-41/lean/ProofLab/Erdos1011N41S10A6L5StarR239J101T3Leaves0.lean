import ProofLab.Erdos1011N41S10A6L5StarR239J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t3_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (3, true, 18), (5, true, 9), (6, true, 9), (8, true, 9), (9, true, 18), (11, true, 18), (12, true, 9), (13, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (19, true, 18), (20, true, 18), (21, true, 4), (22, true, 14), (24, true, 18), (25, true, 18), (26, true, 18), (28, true, 16), (29, true, 2), (30, true, 216), (32, true, 18), (33, true, 18), (34, true, 18), (36, true, 18), (37, true, 18), (38, true, 6), (40, true, 20), (41, true, 10), (42, true, 18), (43, true, 18), (44, true, 18), (45, true, 18), (46, true, 18), (47, true, 18), (49, true, 36), (50, true, 18), (51, true, 36), (53, true, 8), (54, true, 10), (55, true, 20), (56, true, 2), (57, true, 2), (58, true, 12), (60, true, 2), (61, true, 20), (63, true, 9), (65, true, 18), (68, true, 18), (69, true, 18), (70, true, 18), (71, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t3_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (7, true, 2), (8, true, 6), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (23, true, 2), (26, true, 2), (27, true, 4), (28, true, 2), (31, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (39, true, 4), (48, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (59, true, 2), (62, true, 2), (64, true, 1), (66, true, 2), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
