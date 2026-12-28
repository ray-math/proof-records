import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse9)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 11), (28, true, 1), (29, true, 1), (31, true, 1), (39, true, 2), (41, true, 1), (42, true, 14), (44, true, 1), (46, true, 1), (49, true, 1), (57, true, 2), (59, true, 12), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (68, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 2), (78, true, 2), (81, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (87, true, 4), (89, true, 1), (91, true, 1), (93, true, 1), (95, true, 2), (96, true, 2), (97, true, 2), (100, true, 2), (103, true, 14), (104, true, 1), (105, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse9)
    (cert := [(0, true, 120), (3, true, 120), (6, true, 175), (7, true, 185), (9, true, 120), (10, true, 120), (11, true, 130), (12, true, 130), (13, true, 130), (14, true, 280), (15, true, 130), (16, true, 130), (17, true, 130), (18, true, 130), (19, true, 130), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 120), (29, true, 120), (30, true, 120), (31, true, 120), (32, true, 130), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (40, true, 10), (41, true, 120), (42, true, 130), (43, true, 175), (44, true, 120), (45, true, 120), (46, true, 120), (47, true, 185), (48, true, 95), (49, true, 120), (50, true, 10), (51, true, 55), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (58, true, 10), (60, true, 130), (62, true, 240), (64, true, 84), (65, true, 84), (66, true, 72), (67, true, 84), (68, true, 94), (69, true, 84), (70, true, 4), (71, true, 142), (73, true, 240), (76, true, 10), (77, true, 10), (79, true, 10), (80, true, 10), (82, true, 10), (84, true, 10), (88, true, 120), (90, true, 10), (92, true, 60), (94, true, 130), (95, true, 130), (96, true, 130), (97, true, 175), (98, true, 120), (99, true, 120), (101, true, 10), (103, true, 305), (104, true, 120), (105, true, 130), (106, false, 95), (107, false, 315), (108, false, 55), (109, false, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse9_subset r hr


end ProofLab.Erdos1011N41
