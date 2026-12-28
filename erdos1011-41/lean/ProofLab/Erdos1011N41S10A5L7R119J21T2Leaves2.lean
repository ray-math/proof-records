import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse2)
    (cert := [(0, true, 30), (1, true, 2), (2, true, 28), (4, true, 30), (5, true, 28), (6, true, 2), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 28), (13, true, 30), (15, true, 50), (18, true, 2), (19, true, 30), (20, true, 30), (22, true, 20), (23, true, 2), (25, true, 2), (27, true, 30), (28, true, 30), (29, true, 290), (31, true, 30), (32, true, 60), (33, true, 30), (35, true, 2), (36, true, 80), (39, true, 2), (40, true, 2), (41, true, 2), (44, true, 80), (45, true, 2), (48, true, 2), (49, true, 2), (53, true, 80), (54, true, 30), (55, true, 20), (56, true, 30), (57, true, 30), (58, true, 24), (59, true, 28), (60, true, 10), (61, true, 30), (62, true, 10), (63, true, 30), (65, true, 80), (68, true, 2), (69, true, 22), (70, true, 30), (71, true, 30), (72, true, 2), (73, true, 28), (74, true, 54), (75, true, 1), (76, true, 39), (77, true, 2), (78, true, 30), (79, true, 30), (80, true, 30), (82, true, 30), (84, false, 60), (85, true, 30), (86, false, 290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse2)
    (cert := [(0, true, 56), (1, true, 53), (2, true, 3), (3, true, 53), (4, true, 56), (5, true, 56), (7, true, 56), (8, true, 56), (9, true, 109), (10, true, 56), (11, true, 56), (12, true, 48), (13, true, 109), (14, true, 53), (15, true, 8), (16, true, 19), (17, true, 45), (21, true, 8), (22, true, 56), (23, true, 45), (24, true, 19), (25, true, 56), (26, true, 8), (27, true, 56), (28, true, 109), (30, true, 56), (31, true, 109), (32, true, 373), (33, true, 109), (34, true, 64), (37, true, 48), (38, true, 16), (39, true, 64), (40, true, 64), (41, true, 64), (42, true, 48), (43, true, 16), (45, true, 7), (46, true, 50), (47, true, 7), (48, true, 64), (50, true, 64), (51, true, 56), (52, true, 8), (54, true, 56), (56, true, 8), (57, true, 26), (59, true, 102), (60, true, 56), (63, true, 8), (64, true, 32), (66, true, 32), (67, true, 53), (68, true, 11), (70, true, 90), (71, true, 38), (72, true, 64), (74, true, 128), (75, true, 32), (77, true, 53), (78, true, 56), (79, true, 109), (80, true, 109), (82, true, 109), (84, false, 373), (85, true, 56), (86, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
