import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse11)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 4), (7, true, 6), (8, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 1), (20, true, 12), (21, true, 4), (22, true, 3), (23, true, 1), (24, true, 6), (26, true, 12), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (32, true, 12), (34, true, 24), (38, true, 114), (39, true, 72), (40, true, 6), (41, true, 1), (42, true, 150), (43, true, 12), (44, true, 4), (45, true, 5), (46, true, 2), (47, true, 6), (48, true, 1), (49, true, 12), (51, true, 12), (52, true, 12), (53, true, 12), (54, true, 24), (57, true, 7), (58, true, 66), (61, true, 12), (63, true, 12), (66, true, 19), (67, true, 12), (68, true, 12), (69, true, 24), (71, true, 7), (73, true, 3), (74, true, 16), (76, true, 2), (78, true, 7), (81, true, 5), (82, true, 14), (83, true, 2), (84, true, 12), (85, true, 12), (87, true, 24), (88, true, 6), (89, true, 6), (91, true, 24), (93, true, 12), (94, true, 24), (95, true, 24), (97, true, 1), (99, true, 5), (102, true, 6), (104, true, 6), (105, true, 2), (113, true, 4), (114, false, 114), (115, true, 72), (116, false, 150), (117, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse11)
    (cert := [(0, true, 50), (1, true, 24), (2, true, 50), (4, true, 50), (5, true, 26), (6, true, 20), (7, true, 30), (9, true, 20), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 50), (16, true, 24), (17, true, 30), (19, true, 24), (21, true, 30), (24, true, 30), (25, true, 24), (28, true, 24), (29, true, 2), (31, true, 22), (33, true, 24), (35, true, 50), (36, true, 24), (37, true, 20), (38, true, 166), (40, true, 30), (42, true, 364), (43, true, 24), (45, true, 10), (46, true, 20), (47, true, 30), (49, true, 24), (50, true, 24), (52, true, 24), (53, true, 24), (54, true, 74), (55, true, 20), (56, true, 10), (59, true, 70), (60, true, 50), (61, true, 24), (62, true, 24), (64, true, 10), (65, true, 20), (66, true, 50), (67, true, 24), (68, true, 24), (69, true, 74), (70, true, 30), (72, true, 30), (73, true, 50), (75, true, 10), (77, true, 30), (79, true, 20), (80, true, 10), (81, true, 50), (83, true, 10), (84, true, 24), (86, true, 24), (87, true, 74), (89, true, 24), (90, true, 2), (91, true, 46), (92, true, 26), (93, true, 24), (94, true, 74), (95, true, 72), (96, true, 2), (97, true, 2), (98, true, 3), (100, true, 20), (101, true, 26), (102, true, 50), (103, true, 40), (104, true, 50), (105, true, 50), (106, false, 20), (114, false, 166), (116, false, 364), (117, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse11_subset r hr


end ProofLab.Erdos1011N41
