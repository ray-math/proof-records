import ProofLab.Erdos1011N41S9A5L5R125J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t3_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 7), (10, true, 3), (11, true, 3), (12, true, 31), (15, true, 6), (17, true, 6), (19, true, 1), (20, true, 3), (21, true, 3), (22, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 1), (29, true, 6), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 16), (38, true, 2), (40, true, 3), (41, true, 3), (42, true, 2), (43, true, 3), (44, true, 2), (45, true, 3), (47, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t3_sparse0)
    (cert := [(1, true, 6), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 14), (10, true, 4), (11, true, 6), (13, true, 6), (14, true, 54), (16, true, 10), (18, true, 10), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 2), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 6), (32, true, 6), (33, true, 4), (34, true, 10), (37, true, 30), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 2), (43, true, 5), (44, true, 5), (45, true, 6), (46, true, 6), (47, true, 6), (48, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
