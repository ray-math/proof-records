import ProofLab.Erdos1011N41S9A4L7R119J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t3_sparse1)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (4, true, 24), (6, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 4), (14, true, 11), (15, true, 20), (16, true, 8), (17, true, 2), (18, true, 9), (19, true, 24), (23, true, 11), (24, true, 24), (25, true, 48), (26, true, 11), (28, true, 24), (29, true, 4), (30, true, 11), (31, true, 11), (32, true, 11), (33, true, 28), (35, true, 24), (36, true, 4), (37, true, 13), (38, true, 13), (40, true, 13), (41, true, 24), (42, true, 4), (43, true, 12), (45, true, 16), (46, true, 11), (47, true, 22), (48, true, 15), (49, true, 2), (51, true, 11), (52, true, 13), (53, true, 2), (54, true, 24), (57, true, 11), (58, true, 3), (59, true, 24), (60, false, 24), (61, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t3_sparse1)
    (cert := [(0, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (7, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 2), (15, true, 4), (17, true, 2), (20, true, 4), (21, true, 4), (22, true, 2), (27, true, 2), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 2), (34, true, 4), (35, true, 4), (38, true, 4), (39, true, 2), (41, true, 4), (44, true, 4), (46, true, 2), (47, true, 2), (48, true, 4), (50, true, 2), (54, true, 2), (55, true, 4), (56, true, 1), (58, true, 1), (59, true, 4), (60, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
