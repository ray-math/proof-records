import ProofLab.Erdos1011N41S10A4L5R253J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 4 ++ [⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 4 ++ [⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t4_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 4), (5, true, 4), (6, true, 1), (7, true, 3), (10, true, 4), (11, true, 5), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 1), (21, true, 3), (22, true, 5), (23, true, 2), (24, true, 1), (26, true, 1), (27, true, 3), (28, true, 1), (30, true, 3), (31, true, 6), (33, true, 3), (34, true, 1), (35, true, 5), (36, true, 3), (38, true, 2), (39, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 4 ++ [⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 4 ++ [⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t4_sparse0)
    (cert := [(2, true, 30), (3, true, 14), (4, true, 14), (6, true, 14), (8, true, 4), (9, true, 10), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 14), (17, true, 4), (18, true, 10), (19, true, 14), (21, true, 14), (23, true, 12), (25, true, 16), (26, true, 14), (29, true, 16), (30, true, 6), (32, true, 6), (34, true, 14), (35, true, 26), (37, true, 2), (38, true, 7), (39, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
