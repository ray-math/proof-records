import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse1)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (10, true, 22), (12, true, 22), (13, true, 22), (15, true, 44), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 18), (23, true, 22), (24, true, 20), (25, true, 8), (26, true, 22), (27, true, 328), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 68), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 68), (41, true, 2), (42, true, 22), (43, true, 22), (44, true, 22), (46, true, 2), (50, true, 68), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 2), (55, true, 22), (56, true, 20), (57, true, 8), (58, true, 18), (59, true, 68), (61, true, 22), (62, true, 22), (64, true, 22), (65, true, 22), (66, true, 22), (67, true, 22), (68, true, 2), (69, true, 31), (70, true, 22), (71, true, 22), (73, true, 22), (74, false, 328)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 4), (21, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 28), (35, true, 6), (40, true, 6), (42, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (58, true, 6), (60, true, 6), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (69, true, 3), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (75, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
