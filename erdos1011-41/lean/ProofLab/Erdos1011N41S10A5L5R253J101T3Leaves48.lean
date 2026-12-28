import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(901, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse48)
    (cert := [(0, true, 16), (1, true, 18), (2, true, 18), (7, true, 8), (8, true, 9), (9, true, 9), (10, true, 9), (11, true, 18), (12, true, 18), (13, true, 9), (14, true, 18), (16, true, 2), (19, true, 9), (20, true, 9), (22, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 12), (33, true, 8), (36, true, 9), (38, true, 74), (40, true, 9), (43, true, 9), (46, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (56, true, 20), (59, true, 9), (60, true, 18), (62, true, 2), (65, true, 9), (67, true, 9), (69, true, 18), (70, true, 9), (71, true, 18), (72, true, 9), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 2), (78, true, 2), (80, true, 20), (82, true, 2), (83, true, 2), (84, true, 2), (88, true, 20), (91, true, 2), (93, true, 6), (94, true, 14), (95, true, 12), (96, true, 8), (98, true, 20), (101, true, 9), (103, true, 9), (104, true, 9), (105, true, 9), (112, true, 2), (113, true, 7), (114, true, 18), (115, true, 18), (116, true, 18), (117, true, 10), (118, true, 18), (120, false, 74), (121, true, 18), (122, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse48)
    (cert := [(3, true, 15), (4, true, 15), (5, true, 15), (6, true, 15), (8, true, 15), (10, true, 15), (11, true, 30), (12, true, 30), (14, true, 30), (15, true, 30), (17, true, 3), (18, true, 60), (20, true, 30), (21, true, 30), (22, true, 3), (23, true, 3), (25, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (32, true, 30), (33, true, 30), (34, true, 10), (35, true, 10), (36, true, 40), (37, true, 30), (39, true, 30), (41, true, 60), (42, true, 210), (44, true, 60), (45, true, 255), (47, true, 3), (49, true, 3), (50, true, 3), (53, true, 3), (55, true, 3), (57, true, 63), (58, true, 60), (61, true, 3), (63, true, 50), (64, true, 10), (66, true, 10), (67, true, 20), (68, true, 70), (69, true, 20), (70, true, 60), (72, true, 120), (76, true, 3), (77, true, 3), (79, true, 3), (81, true, 63), (82, true, 3), (83, true, 3), (85, true, 3), (86, true, 18), (87, true, 24), (89, true, 21), (90, true, 3), (92, true, 63), (95, true, 27), (96, true, 21), (97, true, 15), (99, true, 63), (100, true, 60), (102, true, 40), (105, true, 10), (106, true, 70), (107, true, 40), (108, true, 70), (109, true, 30), (110, true, 3), (111, true, 27), (114, true, 27), (115, true, 30), (116, true, 30), (117, true, 30), (119, true, 30), (120, true, 30), (121, false, 255), (125, false, 60), (126, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse48_subset r hr


end ProofLab.Erdos1011N41
