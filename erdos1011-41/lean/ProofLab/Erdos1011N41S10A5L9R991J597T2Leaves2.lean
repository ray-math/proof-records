import ProofLab.Erdos1011N41S10A5L9R991J597T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse2)
    (cert := [(0, true, 48), (6, true, 42), (7, true, 48), (8, true, 16), (9, true, 18), (10, true, 40), (11, true, 18), (12, true, 24), (13, true, 6), (14, true, 22), (15, true, 22), (16, true, 6), (17, true, 16), (18, true, 8), (19, true, 8), (20, true, 16), (21, true, 16), (22, true, 16), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 8), (27, true, 2), (28, true, 10), (29, true, 10), (30, true, 48), (31, true, 16), (32, true, 22), (33, true, 22), (34, true, 16), (35, true, 22), (37, true, 10), (39, true, 10), (40, true, 2), (41, true, 8), (42, true, 8), (44, true, 8), (46, true, 16), (47, true, 88), (48, true, 160), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 22), (56, true, 16), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 16), (67, true, 16), (70, true, 16), (71, true, 16), (72, true, 16), (73, true, 16), (76, true, 16), (77, true, 16), (81, true, 16), (82, true, 16), (84, true, 16), (87, true, 16), (89, true, 16), (90, true, 11), (91, true, 48), (92, true, 40), (93, true, 48), (94, true, 40), (95, true, 48), (96, true, 48), (97, true, 18), (98, true, 16), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 16), (110, true, 16), (111, false, 48), (112, false, 88), (113, false, 160)])
    (bcert := [(1156, false, 8), (1157, false, 8), (1158, false, 8), (1160, false, 8), (1161, false, 8), (1164, false, 8), (1166, false, 8), (1284, false, 8), (1286, false, 8), (1292, false, 8), (1294, false, 8), (1412, false, 8), (1414, false, 8), (1420, false, 8), (1422, false, 8), (1668, false, 8), (1669, false, 8), (1672, false, 8), (1673, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse2)
    (cert := [(0, true, 28), (1, true, 8), (2, true, 2), (3, true, 10), (4, true, 18), (5, true, 16), (6, true, 2), (7, true, 28), (8, true, 18), (9, true, 2), (10, true, 28), (11, true, 10), (12, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (21, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (28, true, 8), (29, true, 10), (30, true, 4), (31, true, 10), (32, true, 18), (33, true, 18), (34, true, 10), (35, true, 18), (36, true, 10), (38, true, 8), (41, true, 10), (42, true, 10), (43, true, 8), (44, true, 2), (45, true, 10), (47, true, 42), (49, true, 18), (55, true, 18), (56, true, 18), (66, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 8), (75, true, 2), (78, true, 6), (79, true, 4), (80, true, 10), (82, true, 10), (83, true, 6), (85, true, 4), (86, true, 10), (88, true, 8), (89, true, 2), (90, true, 9), (92, true, 12), (93, true, 28), (94, true, 28), (95, true, 28), (96, true, 28), (97, true, 10), (98, true, 18), (99, true, 10), (109, true, 18), (110, true, 18), (111, false, 4), (112, false, 42), (113, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
