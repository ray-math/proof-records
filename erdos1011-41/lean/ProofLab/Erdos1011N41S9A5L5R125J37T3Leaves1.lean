import ProofLab.Erdos1011N41S9A5L5R125J37T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t3_sparse1)
    (cert := [(0, true, 2), (1, true, 18), (2, true, 16), (3, true, 18), (4, true, 16), (5, true, 16), (6, true, 18), (7, true, 2), (8, true, 2), (9, true, 16), (10, true, 16), (11, true, 2), (12, true, 42), (13, true, 2), (14, true, 18), (15, true, 18), (16, true, 2), (17, true, 2), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 6), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 6), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 14), (30, true, 18), (31, true, 14), (32, true, 16), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 6), (37, true, 1), (38, true, 29), (39, true, 2), (40, true, 18), (41, true, 18), (42, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
