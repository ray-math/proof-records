import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse6)
    (cert := [(0, true, 91), (2, true, 34), (3, true, 117), (4, true, 124), (5, true, 33), (6, true, 34), (8, true, 91), (9, true, 57), (10, true, 124), (12, true, 90), (13, true, 124), (15, true, 124), (16, true, 80), (17, true, 67), (18, true, 11), (19, true, 91), (20, true, 124), (21, true, 1722), (22, true, 33), (23, true, 33), (24, true, 9), (25, true, 24), (26, true, 33), (27, true, 8), (28, true, 25), (29, true, 33), (30, true, 51), (31, true, 33), (32, true, 33), (33, true, 33), (34, true, 7), (35, true, 44), (37, true, 51), (38, true, 33), (39, true, 33), (40, true, 33), (41, true, 33), (42, true, 135), (44, true, 33), (45, true, 33), (46, true, 33), (47, true, 1620), (48, true, 288), (49, true, 33), (50, true, 47), (51, true, 4), (52, true, 124), (53, true, 33), (54, true, 164), (55, true, 33), (56, true, 51), (57, true, 17), (58, true, 16), (60, true, 51), (61, true, 33), (62, true, 102), (64, true, 33), (65, true, 33), (66, true, 33), (67, true, 1631), (70, true, 7), (71, true, 44), (73, true, 33), (74, true, 33), (77, true, 66), (78, true, 87), (79, true, 33), (80, true, 135), (83, true, 51), (84, true, 33), (85, true, 33), (88, true, 153), (89, true, 33), (91, true, 51), (92, true, 91), (93, true, 40), (94, true, 22), (95, true, 33), (96, true, 135), (99, true, 135), (100, true, 135), (102, true, 91), (103, true, 11), (104, true, 237), (106, true, 33), (107, true, 33), (108, true, 33), (109, true, 51), (110, true, 91), (111, true, 57), (112, true, 124), (113, true, 124), (114, true, 91), (115, true, 33), (117, true, 1620), (118, true, 288), (119, false, 164), (120, true, 124), (121, false, 1664)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 12), (30, true, 1), (34, true, 1), (36, true, 1), (43, true, 2), (48, true, 10), (50, true, 1), (52, true, 2), (56, true, 1), (59, true, 1), (63, true, 2), (68, true, 2), (69, true, 2), (70, true, 1), (72, true, 10), (75, true, 1), (76, true, 1), (78, true, 1), (81, true, 2), (82, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (90, true, 1), (93, true, 1), (94, true, 2), (97, true, 2), (98, true, 2), (101, true, 2), (102, true, 2), (105, true, 4), (109, true, 1), (110, true, 2), (112, true, 2), (114, true, 2), (118, true, 10), (120, true, 2), (121, true, 4), (122, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
