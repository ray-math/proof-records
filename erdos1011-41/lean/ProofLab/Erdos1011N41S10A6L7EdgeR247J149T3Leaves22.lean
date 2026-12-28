import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse22)
    (cert := [(0, true, 4), (3, true, 5), (4, true, 3), (5, true, 4), (6, true, 1), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 1), (15, true, 1), (17, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (25, true, 1), (26, true, 1), (29, true, 2), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 11), (43, true, 5), (44, true, 5), (45, true, 2), (46, true, 5), (50, true, 2), (52, true, 1), (53, true, 2), (54, true, 1), (56, true, 2), (57, true, 4), (58, true, 4), (59, true, 1), (61, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (66, true, 1), (68, true, 4), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (74, true, 2), (76, true, 4), (77, true, 1), (78, true, 2), (79, true, 2), (80, true, 3), (81, true, 1), (83, true, 1), (84, true, 4), (85, true, 1), (86, true, 1), (88, true, 1), (90, true, 2), (91, true, 4), (92, true, 4), (93, true, 5), (94, true, 5), (95, true, 4), (96, true, 1), (97, true, 22), (98, true, 11), (99, true, 5), (101, false, 6), (102, false, 3), (104, true, 8), (105, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse22)
    (cert := [(0, true, 58), (1, true, 14), (2, true, 58), (3, true, 72), (6, true, 58), (7, true, 72), (8, true, 72), (9, true, 72), (10, true, 72), (11, true, 72), (12, true, 72), (14, true, 14), (15, true, 12), (16, true, 2), (18, true, 14), (19, true, 14), (21, true, 14), (22, true, 14), (24, true, 29), (25, true, 14), (27, true, 14), (28, true, 22), (29, true, 7), (30, true, 14), (31, true, 29), (32, true, 14), (33, true, 14), (34, true, 12), (35, true, 2), (36, true, 14), (37, true, 72), (38, true, 72), (39, true, 72), (40, true, 72), (41, true, 72), (42, true, 160), (43, true, 72), (44, true, 66), (45, true, 29), (47, true, 58), (48, true, 58), (49, true, 72), (50, true, 36), (51, true, 10), (52, true, 4), (53, true, 29), (54, true, 14), (55, true, 29), (59, true, 14), (60, true, 14), (62, true, 14), (64, true, 14), (65, true, 29), (66, true, 14), (67, true, 29), (68, true, 7), (69, true, 51), (70, true, 29), (71, true, 14), (73, true, 14), (75, true, 22), (76, true, 65), (77, true, 14), (78, true, 29), (80, true, 44), (81, true, 43), (82, true, 14), (84, true, 58), (85, true, 14), (87, true, 14), (89, true, 14), (90, true, 29), (91, true, 58), (93, true, 72), (94, true, 72), (95, true, 58), (96, true, 14), (97, true, 360), (98, true, 160), (99, true, 72), (101, false, 80), (102, false, 50), (103, true, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse22_subset r hr


end ProofLab.Erdos1011N41
