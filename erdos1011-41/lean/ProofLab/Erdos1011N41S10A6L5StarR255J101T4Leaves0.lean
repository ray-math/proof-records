import ProofLab.Erdos1011N41S10A6L5StarR255J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t4_sparse0)
    (cert := [(1, true, 10), (2, true, 20), (3, true, 20), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 20), (9, true, 10), (11, true, 10), (13, true, 10), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 30), (20, true, 20), (21, true, 20), (23, true, 20), (24, true, 10), (26, true, 20), (27, true, 280), (30, true, 50), (32, true, 24), (33, true, 24), (34, true, 2), (35, true, 20), (36, true, 20), (37, true, 10), (38, true, 24), (39, true, 24), (40, true, 2), (41, true, 4), (42, true, 4), (43, true, 50), (46, true, 50), (49, true, 50), (51, true, 10), (52, true, 20), (53, true, 20), (55, true, 100), (57, true, 20), (58, true, 20), (59, true, 10), (60, true, 25), (62, true, 20), (63, true, 20), (64, true, 20), (66, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 4 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t4_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (7, true, 8), (8, true, 4), (9, true, 4), (10, true, 8), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 10), (20, true, 8), (21, true, 8), (22, true, 4), (23, true, 2), (24, true, 8), (25, true, 8), (28, true, 8), (29, true, 112), (31, true, 18), (32, true, 8), (33, true, 8), (34, true, 2), (35, true, 8), (36, true, 8), (37, true, 2), (38, true, 8), (39, true, 8), (40, true, 2), (44, true, 18), (45, true, 6), (47, true, 8), (48, true, 4), (50, true, 18), (54, true, 18), (56, true, 36), (57, true, 8), (58, true, 8), (59, true, 2), (60, true, 9), (61, true, 8), (62, true, 8), (64, true, 8), (66, true, 8), (68, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
