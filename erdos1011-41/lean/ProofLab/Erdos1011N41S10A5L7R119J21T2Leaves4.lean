import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse4)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (6, true, 70), (7, true, 70), (8, true, 20), (9, true, 32), (10, true, 6), (13, true, 20), (14, true, 70), (16, true, 6), (17, true, 32), (18, true, 38), (20, true, 70), (21, true, 70), (22, true, 70), (23, true, 70), (24, true, 70), (27, true, 70), (28, true, 38), (30, true, 20), (31, true, 70), (32, true, 38), (33, true, 38), (34, true, 38), (35, true, 50), (36, true, 40), (37, true, 38), (38, true, 38), (39, true, 26), (40, true, 12), (41, true, 50), (43, true, 40), (44, true, 70), (45, true, 20), (49, true, 32), (50, true, 26), (51, true, 70), (52, true, 70), (53, true, 20), (54, true, 50), (55, true, 10), (58, true, 30), (60, true, 38), (62, true, 70), (65, true, 58), (66, true, 32), (67, true, 6), (68, true, 32), (69, true, 70), (71, true, 26), (73, true, 19), (74, true, 26), (75, true, 70), (76, true, 70), (77, true, 70), (78, true, 70), (80, true, 70), (81, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse4)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 3), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (19, true, 18), (20, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 4), (35, true, 4), (42, true, 4), (44, true, 1), (46, true, 3), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (53, true, 4), (54, true, 1), (56, true, 1), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (74, true, 2), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 2), (80, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
