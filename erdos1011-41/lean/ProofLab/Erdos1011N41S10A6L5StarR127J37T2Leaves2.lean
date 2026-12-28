import ProofLab.Erdos1011N41S10A6L5StarR127J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 2 ++ [⟨[(777, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t2_sparse2)
    (cert := [(0, true, 144), (1, true, 72), (2, true, 72), (3, true, 72), (4, true, 72), (5, true, 144), (6, true, 144), (7, true, 72), (8, true, 144), (9, true, 144), (10, true, 12), (11, true, 132), (12, true, 12), (13, true, 78), (14, true, 78), (15, true, 78), (16, true, 46), (17, true, 66), (18, true, 12), (19, true, 78), (20, true, 78), (21, true, 78), (22, true, 144), (23, true, 144), (24, true, 144), (25, true, 144), (26, true, 144), (27, true, 144), (28, true, 144), (29, true, 78), (30, true, 42), (31, true, 36), (32, true, 42), (33, true, 36), (34, true, 78), (35, true, 46), (36, true, 54), (37, true, 24), (38, true, 66), (39, true, 24), (40, true, 144), (41, true, 46), (42, true, 66), (43, true, 24), (44, true, 144), (45, true, 66), (46, true, 66), (47, true, 66), (48, true, 36), (49, true, 46), (50, true, 46), (51, true, 98), (52, true, 52), (53, true, 52), (54, true, 90), (55, true, 144), (56, true, 23), (57, true, 55), (58, true, 144), (59, true, 72), (60, true, 962)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
