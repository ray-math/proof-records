import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse0)
    (cert := [(1, true, 2), (2, true, 1), (4, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 4), (21, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (27, true, 1), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 8), (33, true, 37), (36, true, 1), (38, true, 1), (39, true, 1), (41, true, 1), (43, true, 7), (45, true, 1), (46, true, 1), (47, true, 1), (50, true, 7), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 1), (58, true, 7), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 7), (65, true, 7), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 1), (76, true, 2), (77, true, 2), (78, true, 1), (80, false, 8), (81, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse0)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (18, true, 22), (20, true, 44), (21, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 22), (29, true, 22), (30, true, 18), (31, true, 6), (32, true, 328), (34, true, 22), (35, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (42, true, 68), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 68), (51, true, 2), (52, true, 22), (53, true, 22), (54, true, 22), (55, true, 2), (57, true, 68), (59, true, 22), (60, true, 22), (61, true, 22), (62, true, 2), (63, true, 68), (64, true, 14), (66, true, 14), (67, true, 22), (68, true, 18), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (75, true, 2), (76, true, 31), (77, true, 22), (80, false, 328), (81, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
