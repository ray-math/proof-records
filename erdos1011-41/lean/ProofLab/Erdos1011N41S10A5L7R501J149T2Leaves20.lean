import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse20)
    (cert := [(0, true, 44), (1, true, 25), (2, true, 38), (3, true, 13), (4, true, 44), (5, true, 44), (7, true, 38), (8, true, 44), (9, true, 38), (12, true, 19), (15, true, 19), (16, true, 6), (17, true, 38), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (23, true, 6), (24, true, 13), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 38), (30, true, 17), (31, true, 38), (32, true, 44), (33, true, 38), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 152), (47, true, 38), (49, true, 19), (50, true, 7), (51, true, 12), (53, true, 44), (55, true, 13), (57, true, 19), (58, true, 6), (60, true, 19), (61, true, 38), (62, true, 19), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 38), (69, true, 38), (71, true, 38), (72, true, 38), (74, true, 26), (75, true, 12), (76, true, 24), (77, true, 14), (78, true, 76), (81, true, 6), (82, true, 6), (83, true, 2), (84, true, 4), (85, true, 6), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 19), (91, true, 14), (93, true, 5), (95, true, 37), (96, true, 20), (97, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 6), (103, true, 6), (104, true, 4), (105, true, 2), (106, true, 6), (107, true, 19), (108, true, 44), (109, true, 6), (110, true, 44), (111, true, 44), (112, true, 25), (113, true, 6), (114, true, 175), (117, false, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse20)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (14, true, 1), (17, true, 2), (22, true, 1), (29, true, 2), (31, true, 2), (45, true, 2), (46, true, 6), (48, true, 2), (49, true, 1), (51, true, 1), (52, true, 2), (54, true, 1), (56, true, 1), (59, true, 1), (62, true, 1), (63, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (90, true, 1), (92, true, 1), (94, true, 2), (96, true, 1), (107, true, 1), (108, true, 2), (110, true, 2), (111, true, 2), (114, true, 4), (117, true, 2), (119, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse20_subset r hr


end ProofLab.Erdos1011N41
