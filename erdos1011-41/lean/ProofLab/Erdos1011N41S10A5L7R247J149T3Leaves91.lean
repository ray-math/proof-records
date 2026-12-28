import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse91

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf182 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse91)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (19, true, 1), (21, true, 1), (23, true, 2), (24, true, 1), (25, true, 17), (26, true, 1), (27, true, 2), (28, true, 1), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 6), (38, true, 1), (39, true, 1), (40, true, 1), (42, true, 1), (43, true, 3), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 2), (49, true, 1), (50, true, 1), (51, true, 3), (52, true, 1), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 1), (60, true, 1), (61, true, 3), (63, true, 1), (65, true, 2), (66, true, 1), (68, true, 1), (69, true, 3), (72, true, 3), (73, true, 1), (75, true, 1), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (83, false, 17), (88, true, 2), (89, true, 4), (90, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse91_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf183 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse91)
    (cert := [(0, true, 18), (1, true, 4), (2, true, 18), (3, true, 18), (4, true, 14), (5, true, 9), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 4), (12, true, 9), (13, true, 4), (14, true, 9), (15, true, 9), (16, true, 4), (17, true, 4), (18, true, 4), (20, true, 4), (22, true, 6), (23, true, 2), (24, true, 14), (25, true, 96), (26, true, 9), (27, true, 14), (28, true, 4), (29, true, 18), (30, true, 18), (31, true, 9), (32, true, 9), (33, true, 9), (34, true, 9), (36, true, 18), (37, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (43, true, 22), (44, true, 9), (45, true, 4), (46, true, 4), (47, true, 9), (48, true, 18), (49, true, 4), (50, true, 4), (51, true, 22), (52, true, 9), (53, true, 9), (54, true, 18), (55, true, 9), (56, true, 9), (57, true, 18), (58, true, 4), (59, true, 4), (61, true, 22), (62, true, 4), (64, true, 10), (65, true, 2), (66, true, 10), (67, true, 4), (69, true, 22), (70, true, 8), (71, true, 14), (73, true, 4), (74, true, 5), (75, true, 14), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 18), (83, false, 96), (88, true, 14), (89, true, 36), (90, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse91_subset r hr


end ProofLab.Erdos1011N41
