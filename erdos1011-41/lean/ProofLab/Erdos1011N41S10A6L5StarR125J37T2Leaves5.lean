import ProofLab.Erdos1011N41S10A6L5StarR125J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t2_sparse5)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 22), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 42), (7, true, 21), (8, true, 42), (9, true, 21), (10, true, 154), (11, true, 42), (12, true, 18), (13, true, 2), (14, true, 42), (15, true, 42), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 42), (20, true, 28), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 28), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 4), (33, true, 42), (34, true, 42), (35, true, 42), (36, true, 2), (37, true, 42), (38, true, 42), (39, true, 14), (40, true, 14), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 10), (46, true, 88), (47, true, 20), (48, true, 42), (49, true, 21), (50, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
