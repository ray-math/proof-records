import ProofLab.Erdos1011N41S9A5L5R127J101T5Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse1)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 50), (4, true, 50), (5, true, 50), (6, true, 50), (7, true, 20), (8, true, 6), (9, true, 6), (10, true, 6), (15, true, 50), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 50), (20, true, 18), (21, true, 44), (22, true, 10), (23, true, 10), (24, true, 50), (25, true, 44), (26, true, 14), (27, true, 18), (28, true, 44), (29, true, 32), (30, true, 12), (31, true, 44), (32, true, 32), (33, true, 12), (34, true, 30), (35, true, 40), (36, true, 20), (37, true, 50), (38, true, 20), (39, true, 50), (40, true, 50), (41, true, 20), (42, true, 6), (43, true, 29), (44, true, 50), (45, true, 50), (46, true, 50), (47, true, 50), (50, false, 70), (54, true, 50), (55, true, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 5 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t5_sparse1)
    (cert := [(11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (49, false, 1), (53, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
