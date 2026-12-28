import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse13)
    (cert := [(0, true, 6), (2, true, 12), (3, true, 10), (6, true, 12), (7, true, 12), (9, true, 12), (10, true, 12), (11, true, 118), (12, true, 12), (13, true, 12), (14, true, 18), (15, true, 6), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 4), (20, true, 30), (22, true, 4), (23, true, 12), (24, true, 4), (25, true, 12), (26, true, 30), (28, true, 30), (30, true, 30), (32, true, 12), (33, true, 12), (34, true, 6), (35, true, 60), (38, true, 318), (39, true, 138), (40, true, 138), (42, true, 16), (43, true, 526), (44, true, 30), (45, true, 12), (46, true, 12), (47, true, 16), (48, true, 12), (49, true, 4), (50, true, 30), (51, true, 30), (52, true, 30), (53, true, 30), (54, true, 60), (55, true, 168), (60, true, 16), (61, true, 30), (62, true, 30), (65, true, 46), (66, true, 30), (67, true, 30), (68, true, 60), (70, true, 16), (73, true, 46), (74, true, 2), (76, true, 16), (78, true, 8), (79, true, 38), (80, true, 2), (81, true, 30), (83, true, 30), (84, true, 60), (85, true, 12), (86, true, 6), (87, true, 12), (88, true, 60), (91, true, 30), (92, true, 60), (93, true, 60), (94, true, 1), (95, true, 14), (98, true, 12), (99, true, 12), (100, true, 2), (107, false, 138), (108, true, 24), (109, true, 318), (110, false, 138), (111, false, 526), (112, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse13)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 4), (4, true, 10), (5, true, 6), (6, true, 10), (8, true, 6), (9, true, 4), (10, true, 10), (12, true, 10), (13, true, 10), (17, true, 4), (18, true, 5), (21, true, 4), (22, true, 1), (23, true, 4), (25, true, 5), (27, true, 4), (29, true, 4), (31, true, 4), (32, true, 2), (34, true, 2), (36, true, 4), (37, true, 10), (39, true, 16), (40, true, 4), (41, true, 5), (43, true, 70), (44, true, 4), (46, true, 5), (47, true, 5), (48, true, 5), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 14), (56, true, 10), (57, true, 14), (58, true, 9), (59, true, 5), (61, true, 4), (62, true, 4), (63, true, 5), (64, true, 9), (65, true, 1), (66, true, 4), (67, true, 4), (68, true, 14), (69, true, 5), (71, true, 9), (72, true, 6), (75, true, 5), (77, true, 5), (78, true, 10), (82, true, 4), (83, true, 4), (84, true, 14), (87, true, 4), (88, true, 6), (89, true, 6), (90, true, 2), (91, true, 4), (92, true, 14), (93, true, 14), (96, true, 4), (97, true, 1), (98, true, 10), (99, true, 10), (100, true, 6), (107, false, 4), (108, true, 5), (110, false, 16), (111, false, 70), (112, true, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse13_subset r hr


end ProofLab.Erdos1011N41
