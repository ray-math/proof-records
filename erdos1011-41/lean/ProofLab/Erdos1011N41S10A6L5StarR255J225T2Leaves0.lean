import ProofLab.Erdos1011N41S10A6L5StarR255J225T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J225t2_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 10), (11, true, 6), (12, true, 2), (13, true, 2), (18, true, 8), (19, true, 2), (20, true, 8), (21, true, 100), (27, true, 18), (30, true, 8), (31, true, 8), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 2), (36, true, 8), (37, true, 8), (38, true, 2), (42, true, 8), (43, true, 8), (44, true, 2), (49, true, 18), (53, true, 18), (54, true, 18), (56, true, 6), (57, true, 4), (58, true, 8), (60, true, 36), (65, true, 9), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (74, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J225t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J225t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 2 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J225t2_sparse0)
    (cert := [(0, true, 32), (1, true, 32), (2, true, 12), (3, true, 32), (4, true, 32), (5, true, 32), (6, true, 20), (7, true, 32), (8, true, 32), (9, true, 32), (11, true, 19), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (20, true, 22), (22, true, 32), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 18), (29, true, 4), (30, true, 22), (31, true, 20), (33, true, 22), (34, true, 20), (36, true, 22), (37, true, 20), (39, true, 2), (40, true, 2), (41, true, 16), (42, true, 22), (43, true, 20), (45, true, 20), (46, true, 2), (47, true, 2), (48, true, 16), (50, true, 13), (51, true, 9), (52, true, 22), (55, true, 22), (57, true, 10), (58, true, 12), (59, true, 10), (61, true, 14), (62, true, 10), (63, true, 20), (64, true, 10), (65, true, 6), (66, true, 32), (67, true, 32), (68, true, 32), (69, true, 32), (70, true, 32), (71, true, 32), (72, true, 32), (74, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J225t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
