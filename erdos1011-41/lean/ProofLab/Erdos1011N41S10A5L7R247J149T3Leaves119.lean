import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse119

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf238 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse119)
    (cert := [(0, true, 28), (3, true, 13), (4, true, 19), (5, true, 9), (6, true, 28), (7, true, 28), (9, true, 28), (10, true, 28), (11, true, 28), (12, true, 28), (13, true, 10), (14, true, 28), (15, true, 28), (16, true, 1), (17, true, 27), (18, true, 1), (19, true, 13), (20, true, 2), (21, true, 1), (22, true, 15), (23, true, 11), (24, true, 4), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 8), (31, true, 21), (32, true, 28), (33, true, 27), (34, true, 28), (35, true, 28), (36, true, 116), (38, true, 15), (39, true, 1), (40, true, 15), (41, true, 28), (42, true, 28), (43, true, 28), (44, true, 15), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 29), (53, true, 15), (54, true, 1), (55, true, 1), (56, true, 22), (57, true, 21), (58, true, 1), (59, true, 1), (60, true, 29), (62, true, 51), (63, true, 43), (65, true, 2), (67, true, 15), (70, true, 43), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 29), (77, true, 1), (78, true, 13), (79, true, 16), (80, true, 1), (82, true, 29), (83, true, 4), (84, true, 25), (86, true, 1), (87, true, 1), (88, true, 12), (90, true, 28), (91, true, 28), (92, true, 17), (93, true, 28), (94, true, 84), (96, true, 111), (97, false, 66), (98, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse119_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf239 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse119)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 2), (7, true, 12), (8, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (16, true, 12), (19, true, 6), (22, true, 6), (25, true, 6), (30, true, 2), (31, true, 8), (32, true, 12), (34, true, 3), (35, true, 12), (37, true, 12), (38, true, 6), (40, true, 6), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 6), (50, true, 6), (51, true, 2), (52, true, 2), (53, true, 6), (56, true, 12), (57, true, 6), (61, true, 10), (62, true, 3), (63, true, 9), (64, true, 9), (66, true, 3), (67, true, 3), (68, true, 6), (69, true, 6), (70, true, 6), (75, true, 4), (76, true, 6), (78, true, 10), (81, true, 10), (85, true, 10), (88, true, 5), (89, true, 1), (90, true, 10), (91, true, 12), (93, true, 12), (94, true, 36), (96, true, 27), (97, false, 9), (98, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse119_subset r hr


end ProofLab.Erdos1011N41
