import ProofLab.Erdos1011N41S10A5L9R471J85T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse4)
    (cert := [(0, true, 3), (1, true, 5), (2, true, 6), (3, true, 2), (4, true, 5), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 10), (14, true, 5), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 5), (20, true, 1), (21, true, 3), (23, true, 5), (24, true, 10), (25, true, 5), (27, true, 10), (29, true, 5), (31, true, 4), (32, true, 5), (33, true, 4), (37, true, 4), (41, true, 5), (42, true, 10), (44, true, 4), (45, true, 4), (49, true, 4), (52, true, 4), (54, true, 6), (55, true, 2), (56, true, 6), (57, true, 5), (58, true, 5), (60, true, 5), (61, true, 10), (63, true, 5), (64, true, 5), (65, true, 10), (67, true, 5), (70, true, 4), (71, true, 1), (73, true, 10), (74, true, 10), (75, true, 10), (77, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 4 ++ [⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t4_sparse4)
    (cert := [(1, true, 10), (5, true, 9), (6, true, 1), (7, true, 10), (8, true, 9), (10, true, 9), (13, true, 10), (16, true, 10), (17, true, 10), (18, true, 20), (19, true, 1), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 1), (24, true, 10), (25, true, 1), (26, true, 190), (28, true, 1), (30, true, 30), (32, true, 1), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (38, true, 20), (39, true, 9), (40, true, 10), (41, true, 2), (42, true, 10), (43, true, 30), (46, true, 20), (47, true, 10), (48, true, 30), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 60), (57, true, 1), (58, true, 1), (59, true, 9), (60, true, 4), (61, true, 10), (62, true, 8), (63, true, 1), (64, true, 1), (65, true, 10), (66, true, 4), (67, true, 9), (68, true, 8), (69, true, 1), (72, true, 14), (73, true, 10), (74, true, 10), (75, true, 10), (77, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
