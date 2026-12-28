import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse1)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (13, true, 4), (14, true, 4), (16, true, 6), (17, true, 4), (18, true, 2), (19, true, 4), (23, true, 4), (25, true, 2), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 2), (33, true, 132), (37, true, 10), (39, true, 4), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 4), (45, true, 10), (46, true, 10), (47, true, 4), (48, true, 4), (49, true, 2), (50, true, 4), (54, true, 4), (59, true, 20), (60, true, 4), (62, true, 4), (67, true, 4), (68, true, 4), (69, true, 2), (70, true, 20), (75, true, 2), (76, true, 4), (77, true, 4), (79, true, 20), (83, true, 4), (84, true, 1), (86, true, 4), (87, true, 4), (91, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 3), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (31, true, 18), (32, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (38, true, 4), (43, true, 4), (51, true, 4), (52, true, 1), (53, true, 3), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (61, true, 4), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (78, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (85, true, 2), (88, true, 1), (89, true, 1), (91, true, 1), (93, false, 1), (94, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
