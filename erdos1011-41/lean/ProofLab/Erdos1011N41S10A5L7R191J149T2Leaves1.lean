import ProofLab.Erdos1011N41S10A5L7R191J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse1)
    (cert := [(9, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (120, true, 1), (126, false, 1), (129, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse1)
    (cert := [(0, true, 168), (1, true, 84), (2, true, 112), (3, true, 28), (4, true, 252), (5, true, 254), (6, true, 56), (7, true, 252), (8, true, 252), (9, true, 252), (10, true, 26), (11, true, 226), (12, true, 226), (13, true, 28), (14, true, 26), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 28), (19, true, 26), (20, true, 26), (21, true, 28), (22, true, 28), (23, true, 28), (24, true, 28), (25, true, 28), (26, true, 224), (27, true, 252), (28, true, 26), (29, true, 26), (30, true, 26), (31, true, 26), (32, true, 92), (33, true, 186), (34, true, 14), (35, true, 14), (36, true, 28), (37, true, 28), (38, true, 28), (39, true, 28), (40, true, 28), (41, true, 28), (42, true, 28), (48, true, 252), (49, true, 2096), (50, true, 26), (51, true, 28), (52, true, 28), (53, true, 28), (54, true, 28), (55, true, 252), (56, true, 252), (57, true, 26), (58, true, 26), (59, true, 26), (60, true, 26), (61, true, 278), (62, true, 12), (63, true, 16), (64, true, 28), (65, true, 28), (66, true, 28), (67, true, 28), (68, true, 28), (69, true, 28), (70, true, 28), (71, true, 26), (72, true, 26), (73, true, 278), (74, true, 252), (75, true, 26), (76, true, 224), (77, true, 28), (78, true, 26), (79, true, 26), (80, true, 278), (81, true, 226), (82, true, 26), (83, true, 28), (84, true, 28), (85, true, 28), (86, true, 28), (87, true, 56), (88, true, 28), (89, true, 280), (90, true, 140), (91, true, 26), (92, true, 28), (93, true, 56), (94, true, 280), (95, true, 140), (96, true, 252), (97, true, 26), (98, true, 278), (99, true, 26), (100, true, 26), (101, true, 278), (102, true, 26), (103, true, 252), (104, true, 26), (105, true, 278), (106, true, 28), (107, true, 28), (108, true, 28), (109, true, 28), (110, true, 28), (111, true, 26), (112, true, 278), (113, true, 174), (114, true, 104), (115, true, 13), (116, true, 113), (117, true, 280), (118, true, 196), (119, true, 224), (120, true, 280), (121, true, 252), (122, true, 28), (123, false, 26), (126, false, 26), (128, true, 252), (130, false, 278), (131, false, 2096)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
