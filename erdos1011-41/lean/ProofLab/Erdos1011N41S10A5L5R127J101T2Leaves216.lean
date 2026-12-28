import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse216

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf432 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse216)
    (cert := [(1, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 12), (14, true, 14), (16, true, 2), (18, true, 2), (20, true, 14), (22, true, 14), (23, true, 14), (25, true, 2), (27, true, 2), (29, true, 2), (32, true, 2), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 2), (38, true, 14), (39, true, 14), (40, true, 14), (42, true, 14), (44, true, 218), (45, true, 14), (48, true, 2), (49, true, 2), (51, true, 2), (55, true, 2), (56, true, 218), (58, true, 14), (59, true, 14), (61, true, 14), (64, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (71, true, 204), (75, true, 28), (77, true, 2), (79, true, 28), (81, true, 14), (84, true, 28), (86, true, 14), (88, true, 2), (90, true, 2), (92, true, 2), (94, true, 2), (97, true, 2), (99, true, 2), (100, true, 5), (101, true, 14), (102, true, 14), (103, true, 14), (104, true, 14), (105, true, 14), (107, true, 14), (110, true, 246), (111, false, 204), (112, true, 28), (113, true, 218)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse216_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf433 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse216)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 66), (4, true, 22), (6, true, 154), (7, true, 22), (8, true, 22), (9, true, 22), (11, true, 22), (12, true, 22), (15, true, 16), (17, true, 16), (19, true, 22), (21, true, 22), (23, true, 22), (24, true, 16), (26, true, 16), (28, true, 16), (30, true, 12), (31, true, 4), (33, true, 248), (34, true, 22), (37, true, 16), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 132), (42, true, 22), (43, true, 132), (45, true, 22), (46, true, 6), (47, true, 6), (48, true, 4), (49, true, 16), (50, true, 16), (52, true, 6), (53, true, 2), (54, true, 2), (55, true, 6), (57, true, 226), (58, true, 22), (59, true, 22), (60, true, 132), (62, true, 22), (63, true, 16), (65, true, 16), (67, true, 16), (70, true, 16), (72, true, 22), (73, true, 358), (74, true, 44), (76, true, 16), (78, true, 44), (80, true, 22), (82, true, 22), (83, true, 22), (85, true, 22), (87, true, 16), (89, true, 16), (91, true, 16), (93, true, 16), (95, true, 10), (96, true, 6), (98, true, 5), (99, true, 6), (101, true, 22), (102, true, 22), (103, true, 22), (104, true, 22), (105, true, 248), (107, true, 22), (110, true, 308), (111, true, 380), (112, false, 132), (113, false, 226)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse216_subset r hr


end ProofLab.Erdos1011N41
