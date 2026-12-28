import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse17)
    (cert := [(0, true, 18), (2, true, 18), (3, true, 18), (6, true, 18), (7, true, 18), (9, true, 2), (10, true, 16), (12, true, 16), (13, true, 8), (14, true, 18), (15, true, 18), (16, true, 2), (17, true, 9), (18, true, 2), (19, true, 9), (20, true, 9), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 14), (26, true, 6), (28, true, 9), (29, true, 74), (31, true, 2), (33, true, 9), (35, true, 9), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 20), (42, true, 18), (43, true, 18), (44, true, 9), (46, true, 16), (47, true, 18), (48, true, 18), (49, true, 2), (50, true, 2), (52, true, 18), (53, true, 9), (54, true, 2), (55, true, 2), (57, true, 20), (58, true, 9), (59, true, 9), (60, true, 18), (63, true, 9), (64, true, 9), (65, true, 18), (67, true, 2), (68, true, 2), (69, true, 6), (70, true, 14), (71, true, 2), (72, true, 16), (73, true, 4), (74, true, 2), (75, true, 20), (78, true, 20), (81, true, 2), (82, true, 7), (84, true, 18), (86, true, 18), (87, true, 10), (88, true, 18), (99, true, 36), (100, true, 52), (101, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse17)
    (cert := [(0, true, 60), (1, true, 26), (2, true, 60), (3, true, 36), (4, true, 34), (5, true, 60), (6, true, 24), (8, true, 24), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 60), (17, true, 36), (19, true, 36), (20, true, 36), (26, true, 34), (27, true, 24), (28, true, 36), (30, true, 60), (32, true, 24), (33, true, 12), (34, true, 12), (35, true, 24), (41, true, 34), (42, true, 60), (43, true, 60), (44, true, 12), (45, true, 24), (46, true, 84), (47, true, 60), (51, true, 12), (52, true, 60), (53, true, 24), (56, true, 34), (58, true, 36), (60, true, 60), (61, true, 36), (62, true, 12), (63, true, 36), (64, true, 12), (65, true, 84), (66, true, 12), (69, true, 16), (70, true, 18), (72, true, 34), (76, true, 34), (77, true, 26), (79, true, 8), (80, true, 6), (82, true, 11), (83, true, 13), (84, true, 60), (85, true, 24), (86, true, 84), (88, true, 60), (89, false, 24), (99, true, 120), (100, true, 144), (101, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse17_subset r hr


end ProofLab.Erdos1011N41
