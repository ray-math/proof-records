import ProofLab.Erdos1011N41S9A4L7R119J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (17, true, 20), (20, true, 6), (27, true, 6), (30, true, 2), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 2), (38, true, 6), (40, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (56, true, 3), (57, true, 2), (60, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t3_sparse0)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 72), (8, true, 4), (9, true, 29), (10, true, 44), (12, true, 8), (13, true, 29), (14, true, 19), (15, true, 10), (16, true, 24), (18, true, 48), (19, true, 29), (21, true, 4), (22, true, 48), (23, true, 29), (24, true, 29), (25, true, 19), (26, true, 10), (28, true, 48), (29, true, 4), (30, true, 48), (31, true, 4), (34, true, 9), (35, true, 48), (36, true, 19), (37, true, 5), (39, true, 52), (40, true, 40), (41, true, 12), (44, true, 19), (45, true, 10), (48, true, 48), (49, true, 33), (50, true, 29), (52, true, 33), (53, true, 48), (54, true, 3), (55, true, 23), (57, true, 48), (59, false, 24), (60, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
