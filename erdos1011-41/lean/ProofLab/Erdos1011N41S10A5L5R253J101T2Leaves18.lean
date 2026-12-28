import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse18)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 30), (3, true, 15), (4, true, 30), (5, true, 15), (7, true, 30), (8, true, 30), (10, true, 30), (11, true, 2), (13, true, 60), (16, true, 30), (17, true, 30), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (25, true, 24), (26, true, 12), (27, true, 26), (28, true, 10), (29, true, 10), (30, true, 40), (31, true, 230), (35, true, 60), (36, true, 270), (37, true, 60), (39, true, 2), (41, true, 30), (42, true, 30), (43, true, 30), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 62), (53, true, 60), (57, true, 2), (59, true, 50), (60, true, 10), (62, true, 10), (63, true, 20), (64, true, 70), (65, true, 20), (67, true, 60), (68, true, 120), (69, true, 2), (71, true, 2), (74, true, 2), (75, true, 62), (78, true, 2), (79, true, 2), (81, true, 2), (82, true, 62), (85, true, 2), (86, true, 62), (88, true, 28), (89, true, 26), (90, true, 8), (92, true, 30), (93, true, 26), (94, true, 6), (95, true, 60), (97, true, 40), (98, true, 10), (99, true, 70), (100, true, 40), (101, true, 70), (102, true, 30), (105, true, 60), (106, true, 1), (107, true, 29), (108, true, 28), (109, true, 15), (110, true, 30), (111, true, 15), (112, true, 30), (116, false, 270), (117, false, 230), (119, true, 60), (120, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse18)
    (cert := [(1, true, 9), (2, true, 9), (4, true, 9), (6, true, 9), (7, true, 9), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 9), (13, true, 10), (14, true, 2), (15, true, 6), (16, true, 9), (17, true, 9), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 36), (29, true, 8), (30, true, 10), (32, true, 108), (33, true, 243), (34, true, 8), (35, true, 10), (36, true, 72), (37, true, 18), (38, true, 153), (40, true, 18), (45, true, 18), (47, true, 18), (49, true, 18), (50, true, 18), (52, true, 36), (53, true, 10), (54, true, 2), (55, true, 6), (56, true, 99), (58, true, 18), (59, true, 4), (61, true, 14), (66, true, 36), (67, true, 18), (68, true, 36), (70, true, 18), (72, true, 18), (73, true, 18), (76, true, 36), (77, true, 18), (79, true, 9), (80, true, 9), (81, true, 18), (83, true, 36), (84, true, 18), (87, true, 36), (91, true, 36), (93, true, 36), (95, true, 4), (96, true, 14), (99, true, 36), (100, true, 1), (101, true, 10), (103, true, 9), (104, true, 9), (105, true, 9), (106, true, 9), (109, true, 9), (111, true, 9), (116, false, 72), (117, true, 108), (118, false, 243), (119, false, 153), (120, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
