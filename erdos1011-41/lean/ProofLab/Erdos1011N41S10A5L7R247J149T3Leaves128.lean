import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse128

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf256 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse128)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (17, true, 1), (21, true, 1), (25, true, 1), (26, true, 2), (37, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (45, true, 1), (49, true, 1), (51, true, 2), (54, true, 2), (55, true, 1), (56, true, 2), (68, true, 1), (69, true, 2), (70, true, 1), (72, true, 2), (74, true, 1), (78, true, 2), (79, true, 1), (82, true, 1), (84, true, 2), (85, true, 1), (87, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (99, true, 1), (101, true, 2), (103, true, 2), (106, true, 2), (107, true, 4), (108, true, 2), (109, true, 2), (110, true, 2), (111, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse128_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf257 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse128)
    (cert := [(0, true, 70), (3, true, 70), (4, true, 6), (5, true, 62), (6, true, 163), (8, true, 62), (9, true, 155), (11, true, 93), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 31), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 23), (23, true, 8), (24, true, 31), (26, true, 62), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 6), (34, true, 2), (35, true, 8), (36, true, 155), (37, true, 155), (38, true, 155), (39, true, 163), (40, true, 155), (41, true, 155), (42, true, 62), (44, true, 155), (45, true, 31), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 31), (50, true, 8), (51, true, 70), (52, true, 39), (53, true, 1), (54, true, 70), (55, true, 163), (57, true, 31), (58, true, 31), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 2), (64, true, 6), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 31), (69, true, 70), (71, true, 23), (73, true, 62), (74, true, 31), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 39), (79, true, 31), (80, true, 23), (81, true, 8), (83, true, 31), (84, true, 69), (86, true, 24), (88, true, 62), (89, true, 16), (90, true, 46), (91, true, 62), (92, true, 62), (93, true, 8), (94, true, 2), (95, true, 6), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 31), (100, true, 70), (101, true, 70), (102, true, 157), (103, true, 163), (104, true, 62), (105, true, 8), (106, true, 109), (107, true, 783), (108, true, 203), (109, true, 155), (110, true, 62), (111, true, 155)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse128_subset r hr


end ProofLab.Erdos1011N41
