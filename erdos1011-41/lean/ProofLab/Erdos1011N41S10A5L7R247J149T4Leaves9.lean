import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse9)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (4, true, 10), (5, true, 12), (7, true, 10), (8, true, 2), (9, true, 2), (10, true, 12), (11, true, 12), (12, true, 22), (13, true, 10), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 6), (18, true, 12), (19, true, 10), (20, true, 12), (21, true, 6), (22, true, 12), (23, true, 6), (24, true, 12), (26, true, 34), (27, true, 12), (28, true, 12), (29, true, 10), (31, true, 34), (32, true, 2), (34, true, 32), (38, true, 68), (40, true, 464), (41, true, 90), (42, true, 12), (43, true, 6), (44, true, 226), (45, true, 34), (47, true, 6), (48, true, 12), (49, true, 6), (50, true, 12), (51, true, 212), (52, true, 34), (54, true, 34), (56, true, 34), (57, true, 34), (58, true, 68), (60, true, 18), (61, true, 34), (62, true, 34), (66, true, 52), (67, true, 34), (68, true, 34), (69, true, 68), (71, true, 18), (73, true, 52), (76, true, 2), (78, true, 18), (80, true, 52), (81, true, 2), (82, true, 200), (85, true, 34), (86, true, 34), (87, true, 68), (89, true, 34), (91, true, 68), (92, true, 34), (93, true, 68), (94, true, 68), (95, true, 1), (97, true, 16), (99, true, 2), (102, true, 12), (103, true, 12), (112, false, 464), (113, false, 90), (114, false, 226), (115, true, 212), (116, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse9)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 10), (3, true, 14), (5, true, 16), (6, true, 20), (8, true, 30), (9, true, 24), (10, true, 50), (11, true, 30), (14, true, 16), (16, true, 20), (20, true, 16), (21, true, 20), (23, true, 20), (25, true, 16), (27, true, 16), (30, true, 16), (33, true, 16), (35, true, 14), (36, true, 30), (37, true, 2), (39, true, 20), (40, true, 222), (41, true, 18), (43, true, 20), (44, true, 110), (45, true, 16), (46, true, 6), (47, true, 10), (48, true, 4), (49, true, 10), (50, true, 10), (52, true, 16), (53, true, 2), (55, true, 14), (56, true, 16), (57, true, 16), (58, true, 46), (59, true, 10), (60, true, 10), (61, true, 16), (62, true, 16), (63, true, 10), (64, true, 30), (65, true, 10), (67, true, 16), (68, true, 16), (69, true, 46), (70, true, 20), (72, true, 30), (73, true, 20), (74, true, 4), (75, true, 6), (77, true, 20), (79, true, 50), (81, true, 10), (83, true, 50), (84, true, 30), (85, true, 16), (86, true, 16), (87, true, 46), (88, true, 16), (90, true, 12), (91, true, 34), (92, true, 16), (93, true, 46), (94, true, 46), (95, true, 3), (96, true, 2), (98, true, 10), (99, true, 30), (100, true, 20), (101, true, 30), (102, true, 50), (103, true, 30), (107, false, 20), (112, false, 222), (113, false, 18), (114, false, 110), (116, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse9_subset r hr


end ProofLab.Erdos1011N41
