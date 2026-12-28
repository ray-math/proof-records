import ProofLab.Erdos1011N41S10A5L9R477J85T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse4)
    (cert := [(1, true, 2), (2, true, 4), (3, true, 2), (4, true, 4), (7, true, 4), (8, true, 4), (10, true, 4), (11, true, 2), (12, true, 4), (14, true, 4), (15, true, 6), (16, true, 1), (17, true, 4), (18, true, 4), (19, true, 2), (24, true, 1), (28, true, 1), (29, true, 4), (32, true, 48), (34, true, 1), (35, true, 10), (37, true, 4), (38, true, 2), (39, true, 4), (41, true, 1), (42, true, 3), (44, true, 4), (45, true, 4), (46, true, 10), (48, true, 10), (50, true, 4), (51, true, 4), (52, true, 2), (53, true, 4), (54, true, 2), (55, true, 4), (56, true, 20), (61, true, 1), (71, true, 1), (74, true, 2), (75, true, 3), (76, true, 3), (77, true, 3), (84, true, 1), (85, true, 1), (87, true, 2), (88, true, 2), (89, true, 3), (90, true, 4), (91, true, 1), (94, true, 4), (96, true, 2), (98, true, 4), (100, true, 4), (102, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse4)
    (cert := [(0, true, 54), (4, true, 74), (5, true, 6), (6, true, 58), (7, true, 74), (8, true, 14), (9, true, 74), (10, true, 58), (11, true, 74), (12, true, 58), (13, true, 58), (14, true, 58), (16, true, 29), (17, true, 20), (20, true, 16), (21, true, 16), (22, true, 16), (23, true, 29), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 29), (29, true, 74), (30, true, 48), (31, true, 44), (33, true, 58), (34, true, 29), (36, true, 20), (39, true, 20), (40, true, 3), (41, true, 26), (43, true, 16), (45, true, 71), (47, true, 20), (49, true, 20), (50, true, 20), (53, true, 20), (57, true, 38), (58, true, 2), (59, true, 38), (60, true, 16), (61, true, 29), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 16), (67, true, 16), (68, true, 16), (69, true, 4), (70, true, 12), (71, true, 29), (72, true, 16), (73, true, 10), (76, true, 48), (77, true, 29), (78, true, 16), (79, true, 4), (80, true, 6), (81, true, 6), (82, true, 10), (83, true, 6), (84, true, 29), (85, true, 26), (86, true, 3), (87, true, 16), (90, true, 71), (92, true, 20), (93, true, 9), (95, true, 74), (96, true, 74), (97, true, 74), (98, true, 58), (99, true, 16), (100, true, 122), (101, true, 44), (102, true, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
