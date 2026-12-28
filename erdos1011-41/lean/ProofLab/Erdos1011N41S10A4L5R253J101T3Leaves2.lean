import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 2), (3, true, 2), (4, true, 2), (8, true, 2), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 3), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 3), (21, true, 2), (22, true, 1), (23, true, 3), (24, true, 1), (33, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse2)
    (cert := [(5, true, 1), (6, true, 1), (7, true, 1), (25, true, 1), (29, false, 1), (32, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
