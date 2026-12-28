import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse7)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 10), (7, true, 21), (8, true, 14), (9, true, 7), (10, true, 10), (11, true, 10), (12, true, 4), (13, true, 6), (14, true, 10), (15, true, 10), (16, true, 4), (17, true, 28), (18, true, 6), (19, true, 184), (20, true, 21), (21, true, 14), (22, true, 7), (23, true, 10), (24, true, 28), (25, true, 10), (26, true, 10), (31, true, 10), (32, true, 38), (34, true, 10), (35, true, 7), (36, true, 14), (37, true, 21), (38, true, 28), (39, true, 21), (40, true, 28), (41, true, 7), (42, true, 14), (43, true, 10), (44, true, 8), (45, true, 2), (46, true, 10), (47, true, 38), (48, true, 10), (49, true, 10), (50, true, 8), (51, true, 2), (52, true, 38), (54, true, 10), (55, true, 38), (56, true, 10), (57, true, 28), (59, true, 10), (60, true, 28), (61, true, 9), (62, true, 3), (63, true, 2), (65, true, 18), (66, true, 28), (67, true, 28), (68, true, 28), (69, true, 28), (74, true, 28), (75, false, 184), (76, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse7)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (7, true, 6), (8, true, 4), (9, true, 2), (16, true, 8), (19, true, 8), (20, true, 6), (21, true, 4), (22, true, 2), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (33, true, 8), (35, true, 2), (36, true, 4), (37, true, 6), (38, true, 8), (39, true, 6), (40, true, 8), (41, true, 2), (42, true, 4), (47, true, 8), (53, true, 8), (55, true, 8), (58, true, 8), (59, true, 8), (61, true, 3), (64, true, 1), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (75, false, 8), (76, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
