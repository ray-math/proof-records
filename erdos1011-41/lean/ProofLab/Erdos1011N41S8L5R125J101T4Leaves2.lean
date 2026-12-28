import ProofLab.Erdos1011N41S8L5R125J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 1), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 1), (9, true, 26), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (17, true, 6), (19, true, 6), (21, true, 6), (23, true, 5), (24, true, 1), (25, true, 5), (26, true, 1), (27, true, 12), (29, true, 5), (30, true, 1), (31, true, 5), (32, true, 1), (33, true, 5), (34, true, 1), (35, true, 2), (36, true, 4), (37, true, 3), (39, true, 5), (40, true, 4), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, false, 26)])
    (bcert := [(110, false, 6), (118, false, 1), (236, false, 1), (238, false, 2), (244, false, 1), (246, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 8), (12, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (28, true, 4), (29, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 1), (38, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (47, false, 8)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
