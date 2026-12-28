import ProofLab.Erdos1011N41S9A4L7R255J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R255J149t2_sparse0)
    (cert := [(10, true, 2), (24, true, 6), (27, true, 2), (29, true, 2), (32, true, 2), (39, true, 1), (41, false, 8)])
    (bcert := [(358, false, 2), (364, false, 2), (366, false, 2), (388, false, 2), (390, false, 2), (396, false, 2), (398, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R255J149t2_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 2), (3, true, 2), (4, true, 4), (5, true, 4), (6, true, 6), (7, true, 2), (8, true, 6), (9, true, 6), (10, true, 12), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 48), (15, true, 6), (16, true, 6), (17, true, 4), (18, true, 18), (19, true, 6), (20, true, 4), (21, true, 4), (22, true, 2), (23, true, 2), (25, true, 6), (26, true, 4), (28, true, 4), (30, true, 2), (31, true, 2), (33, true, 18), (34, true, 18), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 2), (40, true, 7), (42, false, 48)])
    (bcert := [(358, false, 5), (364, false, 5), (388, false, 5), (420, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
