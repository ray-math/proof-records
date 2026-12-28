import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse21)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 4), (4, true, 2), (5, true, 2), (6, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 1), (16, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 3), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 6), (32, true, 6), (33, true, 23), (37, true, 1), (38, true, 1), (40, true, 1), (42, true, 2), (43, true, 1), (44, true, 1), (46, true, 1), (48, true, 1), (51, true, 1), (52, true, 3), (54, true, 1), (56, true, 1), (59, true, 1), (61, true, 2), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 3), (69, true, 1), (71, true, 1), (72, true, 2), (73, true, 1), (75, true, 1), (77, true, 2), (78, true, 1), (80, true, 1), (82, true, 3), (84, true, 1), (87, true, 2), (88, true, 1), (90, true, 1), (92, true, 3), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (100, true, 2), (102, true, 6), (103, true, 1), (104, true, 2), (105, false, 4), (108, true, 18), (110, false, 2), (111, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse21)
    (cert := [(0, true, 30), (1, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 8), (17, true, 15), (19, true, 8), (20, true, 15), (21, true, 15), (22, true, 2), (23, true, 6), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 38), (28, true, 30), (29, true, 30), (30, true, 30), (31, true, 60), (32, true, 60), (34, true, 30), (35, true, 170), (36, true, 15), (39, true, 8), (41, true, 15), (43, true, 15), (45, true, 8), (47, true, 8), (49, true, 8), (50, true, 8), (53, true, 38), (55, true, 15), (57, true, 8), (58, true, 8), (60, true, 30), (62, true, 15), (64, true, 8), (65, true, 8), (67, true, 38), (68, true, 15), (70, true, 30), (71, true, 15), (74, true, 15), (75, true, 15), (76, true, 15), (77, true, 15), (79, true, 8), (81, true, 8), (83, true, 38), (85, true, 8), (86, true, 14), (88, true, 22), (89, true, 2), (90, true, 8), (91, true, 20), (93, true, 14), (94, true, 4), (95, true, 38), (98, true, 8), (99, true, 7), (100, true, 22), (101, true, 30), (102, true, 30), (103, true, 30), (104, true, 30), (105, false, 30), (108, true, 180), (111, true, 30), (112, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse21_subset r hr


end ProofLab.Erdos1011N41
