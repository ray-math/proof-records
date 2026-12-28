import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 4), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 29), (19, true, 5), (21, true, 5), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 5), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 5), (36, true, 2), (37, true, 1), (38, true, 2), (40, true, 11), (41, true, 2), (42, true, 1), (43, true, 2), (44, true, 2), (46, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 3 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 4), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 26), (11, true, 2), (12, true, 4), (16, true, 26), (17, true, 24), (18, true, 4), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 4), (36, true, 2), (37, true, 2), (39, true, 10), (41, true, 1), (42, true, 2), (43, true, 2), (44, true, 2), (45, false, 24), (46, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
