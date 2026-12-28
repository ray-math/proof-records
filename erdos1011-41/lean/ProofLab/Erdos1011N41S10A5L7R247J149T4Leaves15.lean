import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse15)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (6, true, 3), (9, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (16, true, 4), (17, true, 2), (19, true, 5), (20, true, 1), (21, true, 3), (23, true, 3), (28, true, 3), (29, true, 3), (30, true, 21), (31, true, 3), (33, true, 1), (34, true, 5), (40, true, 5), (41, true, 1), (42, true, 24), (45, true, 6), (50, true, 3), (51, true, 3), (52, true, 18), (53, true, 3), (54, true, 3), (58, true, 12), (61, true, 6), (64, true, 5), (65, true, 1), (66, true, 1), (67, true, 4), (68, true, 7), (69, true, 2), (70, true, 5), (71, true, 3), (73, true, 6), (76, true, 12), (78, true, 3), (79, true, 3), (82, true, 6), (84, true, 3), (85, true, 3), (87, true, 6), (89, true, 3), (91, true, 3), (93, true, 3), (95, true, 3), (96, true, 3), (98, true, 3), (108, true, 21), (109, true, 3), (110, false, 18), (111, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse15)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (5, true, 2), (7, true, 12), (8, true, 2), (9, true, 10), (10, true, 10), (11, true, 38), (12, true, 12), (13, true, 12), (15, true, 12), (17, true, 11), (18, true, 12), (19, true, 10), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 8), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 24), (30, true, 144), (31, true, 12), (32, true, 48), (35, true, 11), (36, true, 194), (37, true, 12), (38, true, 12), (39, true, 12), (41, true, 11), (43, true, 12), (44, true, 11), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 12), (50, true, 24), (52, true, 84), (54, true, 11), (55, true, 12), (56, true, 12), (57, true, 1), (58, true, 22), (59, true, 12), (60, true, 12), (62, true, 24), (63, true, 11), (68, true, 23), (72, true, 10), (74, true, 11), (75, true, 4), (77, true, 19), (78, true, 10), (80, true, 12), (81, true, 12), (82, true, 24), (83, true, 12), (84, true, 24), (86, true, 12), (88, true, 24), (90, true, 24), (92, true, 5), (94, true, 1), (95, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (106, false, 48), (107, true, 24), (108, true, 144), (109, true, 12), (110, false, 84), (111, true, 12), (112, false, 194)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse15_subset r hr


end ProofLab.Erdos1011N41
