import ProofLab.Erdos1011N41S10A5L7R127J21T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse2)
    (cert := [(3, true, 12), (4, true, 12), (7, true, 12), (8, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (14, true, 12), (15, true, 2), (16, true, 7), (17, true, 7), (19, true, 10), (20, true, 5), (21, true, 2), (22, true, 7), (30, true, 12), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (35, true, 7), (36, true, 2), (37, true, 5), (41, true, 2), (43, true, 8), (44, true, 7), (45, true, 5), (46, true, 2), (48, true, 5), (49, true, 2), (50, true, 7), (51, true, 8), (53, true, 2), (54, true, 7), (55, true, 7), (57, true, 5), (59, true, 12), (60, true, 4), (61, true, 6), (63, true, 4), (64, true, 10), (65, true, 5), (67, true, 6), (69, true, 6), (70, true, 4), (72, true, 10), (75, true, 3), (76, true, 12), (77, true, 2), (79, true, 4), (80, true, 12), (81, true, 3), (83, true, 6), (84, true, 5), (86, true, 2), (88, true, 12), (90, true, 12), (91, true, 12), (92, true, 12), (93, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t3_sparse2)
    (cert := [(0, true, 138), (1, true, 138), (2, true, 138), (5, true, 138), (6, true, 138), (9, true, 138), (13, true, 138), (15, true, 6), (16, true, 72), (17, true, 72), (18, true, 115), (20, true, 6), (21, true, 66), (22, true, 72), (23, true, 138), (24, true, 138), (25, true, 138), (26, true, 138), (27, true, 66), (28, true, 138), (29, true, 138), (35, true, 72), (36, true, 54), (38, true, 18), (39, true, 69), (40, true, 23), (42, true, 23), (44, true, 72), (47, true, 72), (48, true, 54), (49, true, 18), (50, true, 72), (52, true, 115), (54, true, 72), (56, true, 72), (57, true, 66), (58, true, 12), (59, true, 138), (62, true, 115), (64, true, 84), (65, true, 66), (66, true, 66), (68, true, 69), (69, true, 23), (71, true, 23), (73, true, 115), (74, true, 60), (76, true, 138), (78, true, 18), (81, true, 138), (82, true, 30), (83, true, 48), (84, true, 43), (85, true, 29), (87, true, 138), (88, true, 138), (89, true, 894)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
