import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse8)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 3), (9, true, 2), (10, true, 3), (11, true, 2), (12, true, 1), (13, true, 4), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 3), (21, true, 2), (22, true, 5), (23, true, 5), (24, true, 8), (25, true, 5), (26, true, 5), (27, true, 4), (28, true, 1), (29, true, 8), (30, true, 8), (31, true, 5), (32, true, 3), (33, true, 3), (34, true, 7), (35, true, 2), (36, true, 8), (37, true, 2), (38, true, 3), (39, true, 2), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 1), (45, true, 3), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (51, true, 16), (52, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
