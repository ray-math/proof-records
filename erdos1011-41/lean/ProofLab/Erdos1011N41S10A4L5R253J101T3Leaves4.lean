import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse4)
    (cert := [(0, true, 20), (1, true, 16), (2, true, 16), (3, true, 20), (4, true, 56), (5, true, 16), (6, true, 36), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 20), (12, true, 20), (13, true, 14), (14, true, 36), (15, true, 28), (16, true, 8), (17, true, 10), (18, true, 4), (19, true, 14), (20, true, 36), (24, true, 36), (25, true, 72), (26, true, 14), (27, true, 6), (28, true, 8), (29, true, 14), (30, true, 36), (31, true, 4), (32, true, 32), (33, true, 8), (34, true, 28), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 14), (39, true, 8), (40, true, 6), (41, true, 24), (42, true, 12), (43, true, 14), (44, true, 20), (45, true, 16), (46, true, 48), (47, true, 24), (48, true, 8), (49, true, 28), (50, true, 72), (51, true, 12), (52, true, 2), (53, true, 14), (54, true, 14), (55, true, 8), (56, true, 6), (57, true, 14), (58, true, 4), (59, true, 10), (60, true, 14), (61, true, 24), (62, true, 12), (63, true, 52), (64, true, 20), (65, true, 7), (66, true, 11), (67, true, 36), (68, true, 36), (69, true, 22), (70, true, 36), (71, true, 36), (72, true, 36), (73, false, 36), (76, true, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse4)
    (cert := [(20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (73, false, 1), (75, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
