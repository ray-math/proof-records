import ProofLab.Erdos1011N41S10A5L9R991J597T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse3)
    (cert := [(0, true, 94), (1, true, 38), (2, true, 2), (3, true, 38), (4, true, 40), (5, true, 86), (8, true, 126), (9, true, 6), (10, true, 94), (12, true, 132), (14, true, 94), (15, true, 94), (16, true, 94), (17, true, 18), (18, true, 38), (19, true, 38), (21, true, 6), (22, true, 94), (23, true, 6), (24, true, 94), (25, true, 6), (26, true, 94), (27, true, 6), (28, true, 6), (29, true, 94), (31, true, 6), (34, true, 30), (35, true, 32), (36, true, 32), (38, true, 32), (39, true, 94), (40, true, 88), (41, true, 6), (42, true, 32), (43, true, 94), (45, true, 76), (46, true, 12), (47, true, 6), (48, true, 32), (49, true, 32), (50, true, 32), (52, true, 32), (53, true, 94), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 6), (66, true, 94), (67, true, 100), (70, true, 6), (73, true, 6), (75, true, 6), (78, true, 6), (79, true, 6), (83, true, 6), (86, true, 32), (87, true, 6), (88, true, 32), (89, true, 32), (90, true, 6), (91, true, 38), (94, true, 6), (95, true, 32), (98, true, 32), (99, true, 38), (101, true, 32), (102, true, 30), (103, true, 2), (104, true, 6), (105, true, 38), (106, true, 6), (107, true, 24), (108, true, 14), (109, true, 12), (111, true, 16), (112, true, 10), (113, true, 6), (115, true, 38), (116, true, 6), (117, true, 47), (118, true, 92), (119, true, 132), (120, true, 126), (121, true, 38), (122, true, 126), (123, true, 126), (124, true, 126), (125, true, 8), (126, true, 32), (128, true, 6), (129, true, 94), (130, true, 100), (132, true, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse3)
    (cert := [(0, true, 102), (1, true, 18), (2, true, 4), (6, true, 28), (7, true, 10), (8, true, 36), (10, true, 66), (11, true, 10), (12, true, 102), (13, true, 14), (14, true, 66), (15, true, 66), (16, true, 66), (17, true, 30), (19, true, 36), (20, true, 22), (22, true, 66), (23, true, 22), (24, true, 66), (25, true, 22), (26, true, 66), (27, true, 22), (28, true, 22), (29, true, 66), (30, true, 22), (32, true, 26), (33, true, 36), (35, true, 4), (37, true, 66), (38, true, 14), (39, true, 66), (40, true, 66), (42, true, 14), (43, true, 44), (44, true, 22), (46, true, 22), (47, true, 44), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (65, true, 66), (67, true, 66), (68, true, 22), (69, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (75, true, 4), (76, true, 18), (77, true, 22), (78, true, 22), (80, true, 22), (81, true, 22), (82, true, 4), (83, true, 18), (84, true, 6), (85, true, 16), (86, true, 14), (88, true, 14), (89, true, 14), (91, true, 8), (92, true, 2), (93, true, 4), (96, true, 14), (97, true, 14), (99, true, 8), (100, true, 6), (101, true, 14), (103, true, 14), (105, true, 14), (107, true, 14), (110, true, 14), (114, true, 14), (117, true, 33), (118, true, 102), (119, true, 102), (120, true, 102), (121, true, 102), (122, true, 102), (123, true, 102), (124, true, 102), (125, true, 66), (126, true, 14), (127, true, 22), (129, true, 66), (130, true, 66), (131, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
