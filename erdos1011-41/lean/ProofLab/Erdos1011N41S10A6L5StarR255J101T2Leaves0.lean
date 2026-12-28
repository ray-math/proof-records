import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse0)
    (cert := [(0, true, 10), (1, true, 20), (3, true, 20), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 20), (9, true, 10), (10, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 30), (18, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 10), (25, true, 280), (28, true, 50), (30, true, 20), (31, true, 20), (32, true, 10), (33, true, 20), (34, true, 20), (35, true, 10), (36, true, 24), (37, true, 24), (38, true, 2), (39, true, 50), (41, true, 50), (44, true, 50), (46, true, 20), (47, true, 10), (48, true, 20), (49, true, 100), (51, true, 24), (52, true, 24), (53, true, 2), (54, true, 4), (55, true, 4), (56, true, 25), (57, true, 20), (59, true, 20), (60, true, 20), (61, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t2_sparse0)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 1), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (27, true, 24), (29, true, 4), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (40, true, 4), (42, true, 4), (43, true, 2), (45, true, 2), (46, true, 4), (50, true, 8), (51, true, 2), (52, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
