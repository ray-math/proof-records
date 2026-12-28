import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse2)
    (cert := [(0, true, 24), (3, true, 84), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 84), (9, true, 84), (10, true, 19), (11, true, 30), (12, true, 24), (13, true, 84), (14, true, 65), (16, true, 84), (17, true, 84), (19, true, 54), (21, true, 54), (24, true, 65), (25, true, 30), (26, true, 24), (27, true, 54), (29, true, 84), (31, true, 84), (32, true, 318), (34, true, 84), (36, true, 54), (39, true, 54), (41, true, 46), (43, true, 19), (44, true, 54), (46, true, 30), (47, true, 24), (48, true, 30), (49, true, 24), (50, true, 54), (52, true, 46), (53, true, 19), (54, true, 54), (56, true, 54), (57, true, 12), (58, true, 60), (59, true, 30), (60, true, 36), (62, true, 57), (63, true, 8), (65, true, 138), (69, true, 24), (70, true, 38), (71, true, 27), (73, true, 65), (77, true, 84), (78, true, 54), (80, true, 18), (81, true, 6), (82, true, 24), (83, true, 30), (84, true, 24), (85, true, 84), (86, true, 24), (87, true, 24), (88, true, 5), (89, true, 7), (90, true, 30), (91, true, 24), (92, true, 84), (94, true, 84), (95, true, 84), (96, true, 84), (97, false, 318)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse2)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 1), (3, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (12, true, 7), (15, true, 7), (17, true, 7), (18, true, 5), (19, true, 6), (20, true, 6), (22, true, 6), (23, true, 6), (25, true, 6), (27, true, 5), (28, true, 1), (29, true, 45), (30, true, 30), (31, true, 7), (33, true, 7), (34, true, 7), (35, true, 38), (37, true, 6), (38, true, 1), (40, true, 5), (41, true, 10), (42, true, 2), (45, true, 6), (46, true, 2), (47, true, 4), (49, true, 6), (51, true, 6), (52, true, 7), (53, true, 5), (55, true, 6), (56, true, 6), (58, true, 18), (61, true, 12), (64, true, 7), (66, true, 7), (67, true, 3), (68, true, 1), (70, true, 10), (72, true, 2), (73, true, 5), (74, true, 7), (75, true, 1), (76, true, 7), (77, true, 1), (79, true, 9), (84, true, 18), (90, true, 6), (91, true, 7), (92, true, 7), (94, true, 45), (95, true, 7), (96, true, 7), (97, true, 7), (98, false, 38), (99, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
