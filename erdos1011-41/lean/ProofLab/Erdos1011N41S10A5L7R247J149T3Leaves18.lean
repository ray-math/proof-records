import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse18)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 10), (4, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 7), (15, true, 12), (16, true, 7), (17, true, 7), (18, true, 12), (19, true, 12), (21, true, 12), (23, true, 12), (26, true, 24), (29, true, 204), (30, true, 48), (31, true, 2), (32, true, 5), (33, true, 48), (34, true, 12), (35, true, 10), (36, true, 12), (37, true, 7), (38, true, 12), (39, true, 7), (40, true, 12), (41, true, 12), (43, true, 12), (44, true, 12), (45, true, 12), (46, true, 24), (47, true, 5), (48, true, 2), (49, true, 12), (51, true, 12), (54, true, 19), (55, true, 36), (58, true, 12), (59, true, 12), (60, true, 24), (61, true, 7), (62, true, 5), (64, true, 12), (65, true, 2), (66, true, 2), (67, true, 5), (68, true, 2), (69, true, 5), (71, true, 14), (72, true, 2), (73, true, 12), (74, true, 12), (75, true, 24), (76, true, 12), (77, true, 24), (78, true, 12), (79, true, 24), (80, true, 24), (81, true, 1), (82, true, 5), (85, true, 12), (87, true, 12), (88, true, 2), (90, true, 22), (91, true, 12), (92, false, 204), (96, false, 48), (97, true, 12), (99, true, 48), (100, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse18)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (4, true, 2), (5, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (22, true, 1), (24, true, 1), (25, true, 2), (27, true, 1), (28, true, 2), (29, true, 19), (30, true, 4), (31, true, 1), (34, true, 1), (36, true, 2), (37, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (41, true, 1), (42, true, 1), (44, true, 1), (45, true, 1), (46, true, 3), (47, true, 1), (49, true, 1), (50, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (56, true, 4), (57, true, 2), (58, true, 1), (59, true, 1), (60, true, 3), (61, true, 1), (63, true, 1), (64, true, 2), (67, true, 1), (69, true, 1), (70, true, 2), (73, true, 1), (74, true, 1), (75, true, 3), (76, true, 1), (77, true, 3), (78, true, 1), (79, true, 3), (80, true, 3), (83, true, 1), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 4), (88, true, 2), (90, true, 2), (91, true, 2), (92, false, 19), (94, false, 2), (96, false, 4), (97, true, 2), (100, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse18_subset r hr


end ProofLab.Erdos1011N41
