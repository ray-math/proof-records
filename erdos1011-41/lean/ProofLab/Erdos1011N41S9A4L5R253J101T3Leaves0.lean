import ProofLab.Erdos1011N41S9A4L5R253J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t3_sparse0)
    (cert := [(6, true, 2), (18, true, 5), (21, true, 3), (36, true, 2), (38, true, 1), (42, false, 6)])
    (bcert := [(110, false, 1), (118, false, 1), (230, false, 1), (364, false, 1), (366, false, 3), (484, false, 1), (486, false, 3), (494, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 3 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 6), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 26), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 4), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 4), (37, true, 2), (39, true, 3), (40, true, 2), (41, true, 4), (43, false, 26)])
    (bcert := [(366, false, 4), (374, false, 8), (486, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
