import ProofLab.Erdos1011N41S10A5L9R477J85T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse3)
    (cert := [(2, true, 2), (3, true, 4), (4, true, 2), (5, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 6), (16, true, 1), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 4), (24, true, 48), (26, true, 1), (27, true, 10), (29, true, 4), (30, true, 2), (31, true, 4), (32, true, 1), (33, true, 3), (34, true, 4), (35, true, 4), (36, true, 10), (38, true, 10), (40, true, 4), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 4), (46, true, 20), (50, true, 1), (51, true, 1), (52, true, 2), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 2), (60, true, 3), (61, true, 4), (62, true, 1), (65, true, 4), (66, true, 2), (68, true, 4), (69, true, 4), (71, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse3)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 4), (3, true, 10), (4, true, 6), (5, true, 10), (6, true, 10), (7, true, 6), (9, true, 6), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (17, true, 5), (18, true, 4), (21, true, 5), (22, true, 5), (23, true, 10), (25, true, 10), (26, true, 5), (28, true, 4), (31, true, 4), (32, true, 5), (34, true, 5), (35, true, 10), (37, true, 4), (39, true, 4), (41, true, 4), (43, true, 4), (47, true, 6), (48, true, 2), (49, true, 6), (50, true, 5), (51, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (60, true, 5), (61, true, 10), (63, true, 4), (64, true, 1), (66, true, 4), (67, true, 4), (68, true, 10), (69, true, 10), (71, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
