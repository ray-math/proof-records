import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse12)
    (cert := [(0, true, 22), (5, true, 22), (6, true, 2), (7, true, 22), (9, true, 4), (10, true, 18), (11, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 4), (18, true, 9), (20, true, 9), (22, true, 18), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 9), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 28), (39, true, 100), (42, true, 18), (44, true, 4), (45, true, 9), (47, true, 4), (48, true, 4), (49, true, 9), (50, true, 4), (51, true, 9), (53, true, 18), (54, true, 9), (56, true, 9), (58, true, 13), (59, true, 10), (60, true, 4), (61, true, 18), (63, true, 12), (64, true, 6), (65, true, 6), (66, true, 12), (67, true, 18), (68, true, 18), (69, true, 18), (71, true, 36), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 2), (81, true, 2), (82, true, 10), (83, true, 9), (85, true, 9), (88, true, 2), (89, true, 3), (90, true, 13), (91, true, 9), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 22), (98, true, 22), (99, true, 32), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 2), (105, true, 2), (106, true, 9), (107, true, 22), (108, true, 22), (109, true, 22), (110, true, 4), (111, true, 18), (112, true, 4), (113, false, 4), (114, false, 4), (116, true, 76), (118, true, 28), (119, false, 10), (120, false, 4), (122, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse12)
    (cert := [(1, true, 2), (2, true, 1), (3, true, 2), (4, true, 3), (6, true, 1), (7, true, 4), (8, true, 3), (10, true, 4), (11, true, 4), (12, true, 3), (13, true, 1), (14, true, 4), (15, true, 4), (16, true, 4), (18, true, 2), (19, true, 2), (21, true, 4), (28, true, 2), (38, true, 4), (40, true, 4), (41, true, 16), (43, true, 4), (46, true, 2), (49, true, 2), (52, true, 4), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (60, true, 4), (62, true, 4), (63, true, 4), (65, true, 4), (67, true, 4), (68, true, 4), (70, true, 4), (72, true, 8), (84, true, 2), (86, true, 2), (87, true, 4), (92, true, 2), (97, true, 4), (106, true, 2), (107, true, 2), (108, true, 1), (109, true, 4), (110, true, 1), (111, true, 4), (116, true, 4), (118, true, 4), (122, true, 4), (125, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
