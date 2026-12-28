import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse3)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (12, true, 3), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (20, true, 19), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 1), (26, true, 1), (29, true, 4), (35, true, 4), (43, true, 4), (45, true, 1), (47, true, 3), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 4), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (61, true, 1), (62, true, 1), (64, true, 1), (65, true, 1), (67, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (75, false, 1), (76, true, 2), (78, true, 2), (79, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse3)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 64), (11, true, 126), (12, true, 36), (13, true, 62), (16, true, 90), (17, true, 72), (18, true, 62), (19, true, 62), (21, true, 126), (22, true, 126), (23, true, 410), (24, true, 410), (25, true, 284), (26, true, 126), (27, true, 62), (28, true, 90), (30, true, 54), (31, true, 18), (32, true, 62), (33, true, 62), (34, true, 62), (36, true, 126), (37, true, 36), (38, true, 62), (39, true, 62), (40, true, 2), (41, true, 60), (42, true, 126), (44, true, 36), (45, true, 126), (46, true, 36), (49, true, 66), (50, true, 94), (51, true, 64), (53, true, 90), (54, true, 72), (56, true, 126), (58, true, 36), (59, true, 62), (60, true, 32), (63, true, 2), (64, true, 126), (65, true, 64), (66, true, 62), (67, true, 224), (70, true, 31), (71, true, 50), (73, true, 126), (74, true, 126), (75, false, 284), (76, true, 410), (78, true, 410), (79, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
