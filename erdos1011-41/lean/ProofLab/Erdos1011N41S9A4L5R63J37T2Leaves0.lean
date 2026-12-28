import ProofLab.Erdos1011N41S9A4L5R63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse0)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 18), (4, true, 14), (5, true, 4), (6, true, 18), (8, true, 72), (10, true, 6), (11, true, 12), (14, true, 18), (16, true, 18), (17, true, 4), (18, true, 8), (19, true, 6), (20, true, 2), (21, true, 2), (22, true, 14), (23, true, 18), (26, true, 16), (28, true, 20), (29, true, 20), (32, true, 16), (35, true, 36), (36, true, 9), (38, false, 18), (40, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 8), (4, true, 8), (6, true, 8), (7, true, 9), (9, true, 16), (12, true, 8), (13, true, 8), (15, true, 16), (17, true, 7), (19, true, 1), (21, true, 8), (24, true, 8), (25, true, 1), (26, true, 2), (27, true, 9), (28, true, 4), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 13), (34, true, 16), (36, true, 4), (37, false, 9), (38, false, 8), (40, true, 16), (41, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
