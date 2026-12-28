import ProofLab.Erdos1011N41S9A4L7R119J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t2_sparse0)
    (cert := [(0, true, 48), (3, true, 64), (4, true, 48), (5, true, 48), (6, true, 64), (7, true, 32), (10, true, 16), (11, true, 48), (12, true, 16), (14, true, 48), (16, true, 64), (17, true, 48), (18, true, 16), (19, true, 72), (20, true, 6), (22, true, 48), (23, true, 48), (24, true, 24), (25, true, 6), (26, true, 6), (28, true, 592), (31, true, 6), (32, true, 120), (34, true, 6), (35, true, 6), (37, true, 6), (38, true, 120), (42, true, 120), (43, true, 58), (44, true, 58), (45, true, 10), (47, true, 120), (50, true, 48), (51, true, 24), (52, true, 48), (54, true, 6), (55, true, 10), (56, true, 64), (57, true, 10), (58, true, 42), (60, true, 6), (61, true, 36), (62, true, 48), (63, true, 42), (64, true, 3), (66, true, 57), (67, true, 48), (68, true, 48), (69, false, 592)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t2_sparse0)
    (cert := [(0, true, 6), (1, true, 4), (2, true, 6), (6, true, 8), (8, true, 6), (9, true, 8), (10, true, 2), (12, true, 6), (13, true, 6), (15, true, 6), (16, true, 8), (17, true, 6), (18, true, 2), (19, true, 4), (21, true, 2), (23, true, 6), (24, true, 4), (25, true, 2), (27, true, 2), (29, true, 6), (30, true, 44), (31, true, 2), (33, true, 10), (34, true, 2), (35, true, 2), (36, true, 2), (39, true, 10), (40, true, 6), (41, true, 4), (43, true, 6), (44, true, 4), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 6), (50, true, 10), (53, true, 2), (56, true, 6), (58, true, 6), (59, true, 2), (61, true, 4), (62, true, 2), (63, true, 6), (65, true, 2), (66, true, 3), (67, true, 2), (68, true, 6), (69, true, 6), (70, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
