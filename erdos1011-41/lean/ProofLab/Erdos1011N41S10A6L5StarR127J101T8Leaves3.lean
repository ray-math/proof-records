import ProofLab.Erdos1011N41S10A6L5StarR127J101T8Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse3)
    (cert := [(17, true, 1), (20, true, 1), (21, true, 1), (56, true, 1), (59, false, 1), (60, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse3)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 8), (3, true, 14), (4, true, 14), (5, true, 6), (6, true, 14), (7, true, 14), (8, true, 7), (9, true, 7), (10, true, 7), (11, true, 10), (12, true, 4), (13, true, 6), (14, true, 10), (15, true, 7), (16, true, 7), (18, true, 14), (19, true, 14), (22, true, 4), (23, true, 6), (24, true, 6), (25, true, 4), (26, true, 10), (27, true, 14), (28, true, 4), (29, true, 6), (30, true, 10), (31, true, 10), (32, true, 14), (33, true, 10), (34, true, 14), (35, true, 10), (36, true, 8), (37, true, 6), (38, true, 2), (39, true, 4), (40, true, 14), (41, true, 4), (42, true, 4), (43, true, 2), (44, true, 6), (45, true, 7), (46, true, 7), (47, true, 7), (48, true, 7), (49, true, 14), (50, true, 7), (51, true, 7), (52, true, 3), (53, true, 4), (54, true, 14), (55, true, 14), (57, true, 14), (58, true, 14), (59, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
