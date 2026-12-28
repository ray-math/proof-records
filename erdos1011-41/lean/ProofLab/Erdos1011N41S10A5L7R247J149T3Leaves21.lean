import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse21)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 2), (27, true, 1), (28, true, 2), (34, true, 9), (36, true, 1), (38, true, 14), (39, true, 1), (41, true, 2), (42, true, 2), (43, true, 1), (45, true, 4), (46, true, 2), (47, true, 1), (49, true, 2), (50, true, 1), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 3), (56, true, 1), (57, true, 4), (58, true, 2), (59, true, 1), (60, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (69, true, 1), (70, true, 3), (72, true, 1), (73, true, 1), (74, true, 2), (76, true, 1), (77, true, 1), (78, true, 2), (80, true, 1), (82, true, 1), (83, true, 3), (84, true, 1), (86, true, 3), (87, true, 1), (88, true, 3), (89, true, 3), (91, true, 1), (92, true, 1), (93, true, 2), (94, true, 4), (95, true, 2), (96, true, 2), (97, false, 2), (98, true, 4), (99, true, 4), (100, false, 9), (101, false, 2), (105, false, 14), (107, true, 2), (108, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse21)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 10), (10, true, 2), (11, true, 2), (14, true, 1), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 4), (29, true, 2), (30, true, 6), (31, true, 8), (32, true, 10), (33, true, 8), (34, true, 16), (35, true, 2), (37, true, 1), (38, true, 26), (40, true, 2), (41, true, 2), (44, true, 1), (48, true, 1), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (56, true, 1), (59, true, 2), (61, true, 2), (62, true, 1), (65, true, 1), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 1), (74, true, 2), (75, true, 1), (76, true, 1), (77, true, 2), (79, true, 1), (80, true, 2), (81, true, 2), (83, true, 4), (85, true, 2), (86, true, 4), (87, true, 2), (88, true, 4), (89, true, 4), (90, true, 1), (92, true, 2), (94, true, 2), (95, true, 10), (96, true, 2), (98, true, 2), (100, false, 16), (102, false, 8), (104, true, 2), (105, false, 26), (106, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse21_subset r hr


end ProofLab.Erdos1011N41
