import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse166

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf332 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse166)
    (cert := [(0, true, 60), (1, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (12, true, 60), (14, true, 60), (15, true, 50), (16, true, 16), (18, true, 16), (20, true, 30), (21, true, 60), (22, true, 20), (23, true, 50), (24, true, 60), (26, true, 10), (27, true, 60), (28, true, 40), (29, true, 16), (31, true, 16), (33, true, 16), (35, true, 16), (37, true, 60), (38, true, 16), (39, true, 60), (42, true, 16), (43, true, 30), (44, true, 60), (45, true, 20), (46, true, 10), (47, true, 60), (48, true, 40), (49, true, 50), (50, true, 60), (51, true, 4), (53, true, 12), (55, true, 16), (56, true, 16), (58, true, 12), (60, true, 4), (61, true, 1350), (64, true, 110), (66, true, 110), (68, true, 110), (69, true, 12), (71, true, 4), (72, true, 16), (74, true, 16), (78, true, 16), (81, true, 220), (82, true, 16), (85, true, 220), (87, true, 110), (89, true, 220), (91, true, 110), (92, true, 16), (95, true, 16), (96, true, 8), (97, true, 8), (100, true, 16), (101, true, 16), (103, true, 16), (104, true, 39), (105, true, 60), (106, true, 60), (107, true, 60), (108, true, 60), (109, true, 60), (111, false, 16), (115, true, 60), (117, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse166_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf333 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse166)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 6), (13, true, 10), (17, true, 4), (19, true, 4), (22, true, 10), (25, true, 10), (28, true, 10), (30, true, 4), (32, true, 4), (34, true, 4), (36, true, 4), (37, true, 10), (38, true, 40), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 4), (43, true, 10), (45, true, 162), (46, true, 10), (49, true, 10), (52, true, 4), (54, true, 4), (57, true, 4), (59, true, 4), (62, true, 162), (63, true, 10), (65, true, 10), (67, true, 10), (70, true, 4), (73, true, 4), (75, true, 2), (76, true, 2), (77, true, 4), (79, true, 152), (80, true, 20), (83, true, 4), (84, true, 20), (86, true, 10), (88, true, 20), (90, true, 10), (93, true, 4), (94, true, 4), (98, true, 4), (99, true, 4), (102, true, 4), (103, true, 4), (104, true, 1), (105, true, 10), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (111, false, 40), (113, true, 162), (115, true, 30), (116, false, 152), (117, true, 162)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse166_subset r hr


end ProofLab.Erdos1011N41
