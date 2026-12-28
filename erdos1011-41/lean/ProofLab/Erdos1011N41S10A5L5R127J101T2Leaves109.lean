import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse109

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf218 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse109)
    (cert := [(0, true, 60), (1, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (8, true, 60), (9, true, 60), (11, true, 60), (13, true, 60), (14, true, 50), (16, true, 16), (17, true, 16), (19, true, 50), (20, true, 60), (22, true, 30), (23, true, 60), (24, true, 20), (25, true, 10), (26, true, 60), (27, true, 40), (28, true, 16), (30, true, 16), (32, true, 16), (34, true, 16), (36, true, 16), (37, true, 60), (38, true, 60), (40, true, 16), (42, true, 10), (43, true, 60), (44, true, 40), (45, true, 30), (46, true, 60), (47, true, 20), (50, true, 50), (51, true, 60), (52, true, 16), (55, true, 12), (56, true, 4), (58, true, 8), (59, true, 8), (60, true, 16), (62, true, 1350), (65, true, 110), (67, true, 110), (69, true, 110), (71, true, 16), (73, true, 16), (75, true, 16), (76, true, 12), (79, true, 4), (82, true, 220), (83, true, 16), (86, true, 220), (88, true, 110), (90, true, 220), (92, true, 110), (93, true, 12), (95, true, 4), (96, true, 16), (98, true, 16), (100, true, 16), (102, true, 16), (104, true, 16), (105, true, 39), (106, true, 60), (107, true, 60), (108, true, 60), (109, true, 60), (110, false, 16), (111, true, 60), (115, true, 60), (119, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse109_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf219 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse109)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 6), (12, true, 10), (15, true, 4), (18, true, 4), (21, true, 10), (24, true, 10), (27, true, 10), (29, true, 4), (31, true, 4), (33, true, 4), (35, true, 4), (36, true, 30), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 4), (41, true, 162), (43, true, 10), (46, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (53, true, 4), (54, true, 4), (57, true, 4), (61, true, 4), (63, true, 162), (64, true, 10), (66, true, 10), (68, true, 10), (70, true, 4), (72, true, 4), (74, true, 4), (77, true, 2), (78, true, 2), (80, true, 152), (81, true, 20), (84, true, 4), (85, true, 20), (87, true, 10), (89, true, 20), (91, true, 10), (94, true, 4), (97, true, 4), (99, true, 4), (101, true, 4), (103, true, 4), (104, true, 4), (105, true, 1), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (110, false, 30), (111, true, 10), (114, true, 162), (115, true, 20), (117, true, 20), (118, false, 152), (119, true, 162)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse109_subset r hr


end ProofLab.Erdos1011N41
