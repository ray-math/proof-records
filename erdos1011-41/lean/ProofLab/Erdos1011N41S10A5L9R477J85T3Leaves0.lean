import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse0)
    (cert := [(2, true, 24), (4, true, 24), (6, true, 24), (7, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 36), (13, true, 24), (14, true, 48), (15, true, 36), (16, true, 5), (18, true, 24), (21, true, 24), (22, true, 12), (23, true, 5), (26, true, 5), (28, true, 24), (29, true, 288), (33, true, 5), (34, true, 60), (36, true, 24), (37, true, 12), (38, true, 24), (40, true, 5), (41, true, 11), (42, true, 6), (43, true, 24), (44, true, 24), (45, true, 60), (47, true, 60), (50, true, 24), (51, true, 24), (52, true, 12), (53, true, 24), (54, true, 12), (55, true, 24), (56, true, 120), (59, true, 5), (60, true, 5), (61, true, 3), (63, true, 24), (64, true, 19), (65, true, 19), (66, true, 5), (68, true, 5), (70, true, 14), (71, true, 8), (72, true, 19), (73, true, 24), (74, true, 5), (75, true, 25), (77, true, 24), (79, true, 24), (81, false, 24), (82, false, 288)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 5), (5, true, 11), (8, true, 11), (9, true, 11), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 22), (15, true, 11), (17, true, 5), (19, true, 11), (20, true, 11), (24, true, 5), (25, true, 4), (26, true, 1), (27, true, 11), (30, true, 11), (31, true, 99), (32, true, 5), (35, true, 22), (36, true, 11), (38, true, 11), (39, true, 5), (41, true, 4), (42, true, 11), (43, true, 1), (44, true, 11), (46, true, 22), (48, true, 11), (49, true, 11), (50, true, 11), (51, true, 11), (53, true, 22), (57, true, 44), (58, true, 5), (60, true, 5), (61, true, 3), (62, true, 1), (63, true, 11), (64, true, 6), (65, true, 6), (67, true, 5), (69, true, 5), (70, true, 10), (72, true, 11), (73, true, 6), (74, true, 5), (75, true, 6), (76, true, 11), (78, true, 22), (80, false, 11), (82, true, 11), (83, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
