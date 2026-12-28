import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse10)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 4), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 6), (18, true, 1), (21, true, 12), (22, true, 4), (23, true, 3), (24, true, 1), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 12), (32, true, 12), (35, true, 24), (38, true, 210), (39, true, 54), (41, true, 6), (42, true, 1), (43, true, 72), (44, true, 12), (45, true, 4), (46, true, 5), (47, true, 2), (48, true, 6), (49, true, 1), (50, true, 12), (52, true, 12), (53, true, 12), (54, true, 12), (55, true, 24), (57, true, 7), (58, true, 12), (60, true, 12), (62, true, 19), (63, true, 66), (66, true, 12), (67, true, 12), (68, true, 24), (70, true, 7), (73, true, 3), (74, true, 16), (76, true, 2), (78, true, 7), (81, true, 5), (82, true, 14), (83, true, 2), (84, true, 12), (85, true, 12), (87, true, 24), (89, true, 6), (90, true, 6), (91, true, 24), (92, true, 12), (94, true, 24), (95, true, 24), (96, true, 1), (98, true, 5), (101, true, 6), (103, true, 6), (104, true, 2), (112, true, 4), (113, false, 210), (114, false, 54), (115, true, 72), (116, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse10)
    (cert := [(0, true, 30), (1, true, 16), (2, true, 30), (4, true, 10), (5, true, 14), (6, true, 10), (8, true, 20), (9, true, 30), (10, true, 30), (11, true, 50), (12, true, 30), (15, true, 16), (16, true, 10), (17, true, 10), (19, true, 14), (20, true, 2), (22, true, 20), (25, true, 20), (26, true, 16), (28, true, 2), (29, true, 14), (31, true, 16), (33, true, 16), (34, true, 28), (36, true, 18), (37, true, 20), (38, true, 300), (39, true, 50), (40, true, 10), (41, true, 10), (44, true, 16), (46, true, 10), (47, true, 10), (48, true, 20), (50, true, 16), (51, true, 16), (53, true, 16), (54, true, 16), (55, true, 46), (56, true, 20), (58, true, 16), (59, true, 12), (60, true, 4), (61, true, 20), (62, true, 30), (64, true, 50), (65, true, 30), (66, true, 16), (67, true, 16), (68, true, 46), (69, true, 20), (71, true, 10), (72, true, 10), (73, true, 30), (75, true, 10), (77, true, 20), (79, true, 10), (80, true, 10), (81, true, 30), (83, true, 10), (84, true, 16), (85, true, 2), (86, true, 14), (87, true, 46), (88, true, 16), (91, true, 46), (93, true, 16), (94, true, 46), (95, true, 46), (96, true, 3), (97, true, 2), (99, true, 10), (100, true, 14), (101, true, 30), (102, true, 20), (103, true, 50), (104, true, 30), (108, false, 20), (113, false, 300), (114, false, 50), (116, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse10_subset r hr


end ProofLab.Erdos1011N41
