import ProofLab.Erdos1011N41S8L5R125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse0)
    (cert := [(0, true, 6), (1, true, 26), (2, true, 6), (3, true, 6), (4, true, 4), (6, true, 6), (7, true, 20), (8, true, 6), (9, true, 4), (10, true, 48), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 10), (20, true, 10), (22, true, 10), (24, true, 6), (25, true, 4), (26, true, 6), (27, true, 4), (28, true, 20), (30, true, 6), (31, true, 4), (32, true, 6), (34, true, 2), (35, true, 2), (37, true, 10), (39, true, 10), (40, true, 5), (42, true, 6), (43, true, 2), (44, true, 26), (45, true, 6), (46, true, 6), (47, false, 20), (48, false, 48)])
    (bcert := [(110, false, 10), (118, false, 4), (236, false, 4), (238, false, 8), (244, false, 4), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 10), (13, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (29, true, 4), (30, true, 2), (33, true, 2), (36, true, 2), (38, true, 2), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (48, true, 2), (49, false, 10)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
