import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse331

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf662 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse331)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (6, true, 60), (9, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 50), (15, true, 18), (19, true, 18), (20, true, 60), (21, true, 30), (22, true, 20), (23, true, 60), (24, true, 50), (25, true, 60), (26, true, 10), (27, true, 40), (29, true, 18), (30, true, 18), (33, true, 18), (34, true, 12), (35, true, 6), (36, true, 18), (37, true, 60), (38, true, 60), (39, true, 60), (41, true, 18), (42, true, 1270), (45, true, 110), (47, true, 110), (49, true, 110), (51, true, 18), (53, true, 18), (55, true, 18), (56, true, 6), (57, true, 12), (59, true, 30), (60, true, 60), (61, true, 20), (62, true, 10), (63, true, 60), (64, true, 40), (65, true, 50), (66, true, 60), (69, true, 18), (70, true, 6), (72, true, 12), (74, true, 18), (76, true, 18), (78, true, 220), (80, true, 18), (81, true, 220), (83, true, 110), (86, true, 220), (88, true, 110), (89, true, 18), (93, true, 18), (94, true, 18), (96, true, 18), (99, true, 12), (100, true, 6), (103, true, 18), (104, true, 37), (105, true, 60), (107, true, 60), (108, true, 60), (109, true, 60), (110, true, 60), (112, false, 18), (113, true, 60), (114, true, 60), (116, true, 60), (118, false, 1270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse331_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf663 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse331)
    (cert := [(3, true, 22), (4, true, 176), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (16, true, 12), (17, true, 2), (18, true, 10), (20, true, 22), (23, true, 22), (27, true, 22), (28, true, 8), (29, true, 4), (31, true, 12), (32, true, 12), (35, true, 12), (36, true, 274), (37, true, 22), (39, true, 22), (40, true, 22), (41, true, 12), (43, true, 132), (44, true, 154), (46, true, 22), (48, true, 22), (50, true, 12), (52, true, 12), (54, true, 12), (58, true, 12), (59, true, 22), (62, true, 22), (67, true, 22), (68, true, 12), (71, true, 12), (73, true, 12), (75, true, 12), (77, true, 44), (79, true, 12), (81, true, 44), (82, true, 22), (84, true, 22), (85, true, 22), (87, true, 22), (90, true, 12), (91, true, 2), (92, true, 10), (95, true, 12), (97, true, 4), (98, true, 8), (100, true, 2), (101, true, 10), (102, true, 1), (103, true, 10), (105, true, 22), (106, true, 22), (107, true, 22), (108, true, 22), (109, true, 22), (110, true, 22), (112, false, 274), (113, true, 22), (116, true, 44), (118, true, 132), (119, false, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse331_subset r hr


end ProofLab.Erdos1011N41
