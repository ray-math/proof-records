import ProofLab.Erdos1011N41S10A5L9R477J85T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse1)
    (cert := [(0, true, 2), (2, true, 4), (3, true, 2), (5, true, 4), (6, true, 2), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 4), (12, true, 4), (13, true, 6), (15, true, 1), (16, true, 4), (18, true, 2), (19, true, 4), (21, true, 1), (23, true, 1), (24, true, 48), (28, true, 1), (29, true, 10), (31, true, 4), (32, true, 2), (33, true, 4), (35, true, 1), (36, true, 3), (38, true, 4), (39, true, 4), (40, true, 10), (42, true, 10), (45, true, 4), (46, true, 4), (47, true, 2), (48, true, 4), (49, true, 2), (50, true, 4), (51, true, 20), (54, true, 1), (55, true, 1), (57, true, 2), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 1), (63, true, 1), (65, true, 2), (66, true, 2), (67, true, 3), (68, true, 4), (69, true, 1), (70, true, 4), (72, true, 2), (73, true, 4), (76, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse1)
    (cert := [(1, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (17, true, 2), (18, true, 2), (20, true, 1), (22, true, 1), (25, true, 2), (26, true, 18), (27, true, 1), (30, true, 4), (31, true, 2), (33, true, 2), (34, true, 1), (37, true, 2), (38, true, 1), (39, true, 2), (41, true, 4), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (48, true, 4), (52, true, 8), (53, true, 1), (55, true, 1), (56, true, 1), (58, true, 2), (59, true, 1), (60, true, 1), (62, true, 1), (64, true, 1), (65, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 2), (76, true, 2), (77, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
