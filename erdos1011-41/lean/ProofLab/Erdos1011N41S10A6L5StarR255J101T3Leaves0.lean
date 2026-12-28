import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse0)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (7, true, 20), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 20), (13, true, 20), (14, true, 10), (15, true, 30), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 10), (21, true, 20), (22, true, 280), (25, true, 50), (27, true, 24), (28, true, 24), (29, true, 2), (30, true, 20), (31, true, 20), (32, true, 10), (33, true, 24), (34, true, 24), (35, true, 2), (36, true, 4), (37, true, 4), (38, true, 50), (40, true, 50), (43, true, 50), (45, true, 10), (46, true, 20), (47, true, 20), (48, true, 100), (50, true, 20), (51, true, 20), (52, true, 10), (53, true, 25), (54, true, 20), (55, true, 20), (56, true, 20), (58, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 4), (6, true, 4), (7, true, 8), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 8), (13, true, 8), (14, true, 4), (15, true, 10), (16, true, 8), (17, true, 8), (19, true, 8), (20, true, 2), (21, true, 8), (23, true, 4), (24, true, 100), (26, true, 18), (27, true, 8), (28, true, 8), (29, true, 2), (30, true, 8), (31, true, 8), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 2), (39, true, 18), (41, true, 18), (42, true, 8), (43, true, 4), (44, true, 6), (46, true, 18), (49, true, 36), (50, true, 8), (51, true, 8), (52, true, 2), (53, true, 9), (54, true, 8), (55, true, 8), (56, true, 8), (58, true, 4), (59, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
