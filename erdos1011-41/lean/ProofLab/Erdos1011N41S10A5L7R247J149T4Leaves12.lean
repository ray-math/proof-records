import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse12)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (22, true, 1), (24, true, 2), (25, true, 1), (26, true, 17), (27, true, 2), (28, true, 1), (29, true, 2), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 1), (34, true, 6), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 1), (42, true, 3), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 3), (52, true, 1), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 1), (60, true, 1), (61, true, 3), (63, true, 1), (65, true, 2), (66, true, 1), (68, true, 1), (69, true, 3), (72, true, 3), (73, true, 1), (75, true, 2), (76, true, 2), (77, true, 1), (85, true, 2), (86, false, 17), (87, true, 2), (88, true, 2), (89, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse12)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 4), (4, true, 18), (5, true, 14), (6, true, 18), (7, true, 14), (8, true, 4), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 4), (13, true, 9), (14, true, 4), (15, true, 9), (16, true, 9), (17, true, 4), (18, true, 4), (19, true, 4), (21, true, 4), (23, true, 6), (24, true, 2), (25, true, 14), (26, true, 96), (27, true, 14), (28, true, 9), (29, true, 18), (30, true, 4), (31, true, 18), (32, true, 9), (33, true, 9), (35, true, 18), (36, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (42, true, 22), (43, true, 9), (44, true, 4), (45, true, 4), (46, true, 9), (47, true, 9), (48, true, 9), (49, true, 4), (50, true, 4), (51, true, 22), (52, true, 9), (53, true, 9), (54, true, 18), (55, true, 9), (56, true, 9), (57, true, 18), (58, true, 4), (59, true, 4), (61, true, 22), (62, true, 4), (64, true, 10), (65, true, 2), (66, true, 10), (67, true, 4), (69, true, 22), (70, true, 8), (71, true, 14), (73, true, 4), (74, true, 5), (75, true, 18), (76, true, 18), (77, true, 14), (85, true, 18), (86, false, 96), (87, true, 14), (88, true, 18), (89, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse12_subset r hr


end ProofLab.Erdos1011N41
