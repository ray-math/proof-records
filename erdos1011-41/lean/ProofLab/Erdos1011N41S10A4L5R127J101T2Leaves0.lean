import ProofLab.Erdos1011N41S10A4L5R127J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 2 ++ [⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t2_sparse0)
    (cert := [(0, true, 40), (1, true, 5), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 3), (8, true, 7), (10, true, 35), (14, true, 10), (17, true, 10), (20, true, 4), (21, true, 6), (23, true, 10), (24, true, 10), (27, true, 10), (29, true, 20), (31, true, 20), (32, true, 7), (33, true, 1), (34, true, 12), (35, true, 12), (36, true, 2), (37, true, 5), (38, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t2_sparse0)
    (cert := [(0, true, 110), (2, true, 30), (3, true, 30), (5, true, 30), (7, true, 12), (8, true, 6), (9, true, 12), (11, true, 80), (12, true, 80), (13, true, 20), (15, true, 10), (16, true, 20), (18, true, 10), (19, true, 110), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 6), (26, true, 12), (27, true, 12), (28, true, 60), (30, true, 60), (32, true, 12), (35, true, 72), (37, true, 15), (38, true, 160), (39, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
