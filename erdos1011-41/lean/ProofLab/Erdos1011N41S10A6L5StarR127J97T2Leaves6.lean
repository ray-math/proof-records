import ProofLab.Erdos1011N41S10A6L5StarR127J97T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse6)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (7, true, 12), (8, true, 72), (9, true, 61), (10, true, 42), (11, true, 30), (12, true, 12), (13, true, 18), (14, true, 24), (15, true, 42), (16, true, 22), (17, true, 72), (18, true, 72), (19, true, 72), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 22), (25, true, 6), (26, true, 36), (27, true, 42), (28, true, 30), (29, true, 12), (30, true, 42), (31, true, 22), (32, true, 72), (33, true, 24), (34, true, 30), (35, true, 30), (36, true, 72), (37, true, 24), (38, true, 54), (39, true, 72), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 36), (44, true, 22), (45, true, 22), (46, true, 11), (47, true, 11), (48, true, 6), (49, true, 28), (50, true, 72), (51, true, 11), (52, true, 31), (53, true, 72), (54, true, 72), (55, true, 72), (56, true, 72), (57, true, 144), (58, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
