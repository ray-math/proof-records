import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse18)
    (cert := [(10, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (55, true, 1), (56, true, 1), (59, true, 1), (61, false, 1), (63, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse18)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 3), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 3), (9, true, 3), (10, true, 57), (11, true, 10), (12, true, 10), (13, true, 67), (14, true, 67), (15, true, 3), (16, true, 13), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 1), (26, true, 2), (27, true, 4), (28, true, 9), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 3), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 10), (37, true, 6), (38, true, 6), (39, true, 3), (40, true, 1), (41, true, 11), (42, true, 3), (43, true, 3), (44, true, 13), (45, true, 3), (46, true, 3), (47, true, 13), (48, true, 3), (49, true, 13), (50, true, 7), (51, true, 1), (52, true, 5), (53, true, 3), (54, true, 2), (55, true, 67), (56, true, 64), (57, true, 10), (58, true, 10), (59, true, 67), (60, true, 10), (61, false, 60), (62, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
