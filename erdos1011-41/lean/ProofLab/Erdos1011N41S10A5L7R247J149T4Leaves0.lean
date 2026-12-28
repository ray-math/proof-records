import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 42), (4, true, 6), (5, true, 14), (6, true, 12), (7, true, 12), (10, true, 14), (12, true, 8), (14, true, 2), (15, true, 14), (16, true, 14), (18, true, 10), (19, true, 14), (20, true, 6), (21, true, 8), (23, true, 2), (24, true, 4), (25, true, 8), (26, true, 8), (27, true, 6), (30, true, 6), (31, true, 6), (33, true, 4), (34, true, 2), (38, true, 6), (39, true, 14), (40, true, 172), (44, true, 8), (45, true, 6), (47, true, 28), (48, true, 8), (49, true, 8), (51, true, 6), (53, true, 6), (55, true, 6), (57, true, 6), (58, true, 20), (61, true, 8), (62, true, 6), (64, true, 2), (65, true, 4), (66, true, 6), (67, true, 14), (68, true, 2), (70, true, 6), (71, true, 6), (72, true, 20), (74, true, 6), (75, true, 2), (77, true, 22), (78, true, 2), (79, true, 6), (80, true, 2), (81, true, 6), (83, true, 14), (84, true, 2), (85, true, 2), (86, true, 6), (88, true, 6), (90, true, 20), (92, true, 6), (94, true, 12), (95, true, 8), (96, true, 4), (98, true, 2), (99, true, 20), (102, true, 2), (103, true, 6), (104, true, 12), (105, true, 1), (106, true, 6), (108, true, 14), (110, true, 14), (111, true, 14), (112, true, 14), (120, false, 28), (121, false, 172)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse0)
    (cert := [(0, true, 70), (1, true, 70), (5, true, 70), (8, true, 70), (9, true, 210), (10, true, 70), (11, true, 60), (12, true, 47), (13, true, 75), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 1), (18, true, 49), (19, true, 70), (20, true, 23), (22, true, 40), (24, true, 23), (25, true, 40), (26, true, 40), (28, true, 1), (29, true, 22), (30, true, 23), (32, true, 23), (35, true, 23), (36, true, 47), (37, true, 46), (41, true, 115), (42, true, 725), (43, true, 45), (44, true, 40), (46, true, 23), (47, true, 140), (48, true, 40), (50, true, 40), (52, true, 23), (54, true, 23), (56, true, 23), (57, true, 23), (59, true, 93), (60, true, 40), (63, true, 23), (64, true, 23), (66, true, 30), (67, true, 30), (68, true, 50), (69, true, 23), (71, true, 23), (73, true, 93), (75, true, 40), (76, true, 29), (77, true, 81), (78, true, 10), (79, true, 20), (80, true, 20), (81, true, 70), (82, true, 10), (83, true, 30), (85, true, 10), (87, true, 23), (89, true, 23), (91, true, 93), (92, true, 23), (93, true, 69), (95, true, 24), (96, true, 21), (97, true, 2), (100, true, 46), (101, true, 47), (102, true, 93), (105, true, 5), (106, true, 23), (107, true, 7), (108, true, 70), (109, true, 70), (111, true, 70), (112, true, 70), (119, false, 45), (120, false, 140), (121, true, 115), (122, false, 725)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
