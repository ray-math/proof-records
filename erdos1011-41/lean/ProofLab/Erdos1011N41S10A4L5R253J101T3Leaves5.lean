import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse5)
    (cert := [(19, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (72, false, 1), (73, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse5)
    (cert := [(0, true, 56), (1, true, 56), (2, true, 120), (3, true, 48), (4, true, 176), (5, true, 492), (6, true, 8), (7, true, 64), (8, true, 28), (9, true, 28), (10, true, 28), (11, true, 56), (12, true, 28), (13, true, 64), (14, true, 42), (15, true, 56), (16, true, 56), (17, true, 42), (18, true, 42), (20, true, 548), (21, true, 548), (22, true, 548), (23, true, 56), (27, true, 436), (28, true, 28), (29, true, 14), (30, true, 14), (31, true, 28), (32, true, 42), (33, true, 56), (34, true, 56), (35, true, 56), (36, true, 28), (37, true, 14), (38, true, 28), (39, true, 14), (40, true, 42), (41, true, 42), (42, true, 42), (43, true, 16), (44, true, 40), (45, true, 42), (46, true, 48), (47, true, 8), (48, true, 40), (49, true, 72), (50, true, 56), (51, true, 112), (52, true, 42), (53, true, 42), (54, true, 42), (55, true, 28), (56, true, 14), (57, true, 42), (58, true, 42), (59, true, 42), (60, true, 56), (61, true, 24), (62, true, 64), (63, true, 24), (64, true, 21), (65, true, 7), (66, true, 56), (67, true, 56), (68, true, 14), (69, true, 492), (70, true, 56), (71, true, 56), (72, true, 1644), (73, false, 56), (75, false, 436)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
