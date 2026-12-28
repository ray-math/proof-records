import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse1)
    (cert := [(0, true, 16), (1, true, 8), (3, true, 18), (5, true, 16), (6, true, 2), (7, true, 10), (8, true, 2), (9, true, 16), (10, true, 18), (11, true, 2), (12, true, 16), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 12), (18, true, 8), (20, true, 2), (21, true, 10), (23, true, 18), (24, true, 8), (27, true, 8), (28, true, 18), (29, true, 144), (32, true, 8), (34, true, 30), (36, true, 8), (38, true, 18), (39, true, 12), (40, true, 12), (41, true, 18), (42, true, 10), (44, true, 10), (45, true, 18), (48, true, 30), (50, true, 6), (51, true, 18), (52, true, 6), (53, true, 18), (54, true, 12), (55, true, 30), (57, true, 60), (59, true, 8), (62, true, 8), (63, true, 10), (64, true, 8), (66, true, 10), (67, true, 10), (70, true, 8), (71, true, 8), (73, true, 18), (74, true, 10), (75, true, 8), (76, true, 2), (77, true, 8), (78, true, 7), (79, true, 18), (80, true, 2), (84, true, 18), (85, false, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse1)
    (cert := [(0, true, 3), (2, true, 2), (3, true, 1), (4, true, 3), (5, true, 3), (9, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (16, true, 3), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 3), (22, true, 1), (25, true, 2), (26, true, 2), (28, true, 2), (30, true, 3), (31, true, 2), (33, true, 17), (35, true, 4), (36, true, 2), (37, true, 1), (38, true, 3), (40, true, 2), (41, true, 2), (43, true, 1), (44, true, 3), (46, true, 2), (47, true, 1), (49, true, 3), (50, true, 1), (51, true, 3), (53, true, 4), (56, true, 4), (58, true, 8), (60, true, 2), (61, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 3), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 2), (74, true, 3), (76, true, 1), (77, true, 2), (81, true, 2), (84, true, 2), (85, true, 3), (87, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
