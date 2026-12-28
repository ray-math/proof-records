import ProofLab.Erdos1011N41S9A5L5R63J37T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t5_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (6, true, 1), (8, true, 1), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 1), (15, true, 1), (16, true, 15), (19, true, 4), (21, true, 4), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 4), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (39, true, 4), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (49, true, 1), (51, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 5 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t5_sparse0)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 10), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 2), (17, true, 4), (18, true, 58), (20, true, 14), (22, true, 14), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 4), (28, true, 14), (29, true, 4), (30, true, 4), (32, true, 2), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 2), (38, true, 4), (40, true, 2), (41, true, 4), (42, true, 4), (44, true, 14), (47, true, 7), (48, true, 4), (51, true, 4), (52, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
