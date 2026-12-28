import ProofLab.Erdos1011N41S10A5L7R127J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (25, true, 2), (26, true, 2), (27, true, 28), (34, true, 6), (45, true, 6), (48, true, 2), (49, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 6), (65, true, 6), (66, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (77, true, 3), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (83, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse1)
    (cert := [(1, true, 8), (2, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (13, true, 8), (15, true, 12), (16, true, 7), (17, true, 7), (18, true, 20), (21, true, 1), (22, true, 1), (23, true, 5), (24, true, 7), (25, true, 80), (26, true, 8), (28, true, 8), (29, true, 72), (30, true, 7), (31, true, 6), (32, true, 1), (33, true, 20), (35, true, 7), (36, true, 1), (37, true, 1), (38, true, 5), (39, true, 1), (40, true, 6), (41, true, 7), (42, true, 8), (43, true, 8), (44, true, 4), (46, true, 7), (47, true, 7), (48, true, 1), (50, true, 2), (51, true, 24), (53, true, 20), (57, true, 2), (58, true, 1), (59, true, 24), (60, true, 20), (62, true, 8), (63, true, 8), (64, true, 4), (68, true, 8), (69, true, 3), (70, true, 16), (72, true, 8), (74, true, 11), (75, true, 8), (76, true, 7), (77, true, 3), (79, true, 8), (81, true, 80), (82, true, 8), (83, true, 8), (84, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
