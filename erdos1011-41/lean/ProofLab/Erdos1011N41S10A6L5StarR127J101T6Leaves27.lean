import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse27)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 9), (8, true, 5), (9, true, 4), (10, true, 7), (11, true, 2), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 16), (20, true, 16), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 16), (25, true, 7), (26, true, 2), (27, true, 9), (28, true, 9), (29, true, 16), (30, true, 3), (31, true, 14), (32, true, 8), (33, true, 7), (34, true, 11), (35, true, 7), (36, true, 2), (37, true, 7), (38, true, 16), (39, true, 2), (40, true, 2), (41, true, 16), (42, true, 16), (43, true, 16), (44, true, 16), (45, true, 1), (46, true, 7), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 16), (52, true, 16), (53, true, 48), (55, true, 32), (56, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
