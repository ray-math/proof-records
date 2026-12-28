import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse19)
    (cert := [(0, true, 518), (1, true, 848), (3, true, 848), (6, true, 644), (8, true, 848), (9, true, 644), (11, true, 848), (12, true, 2856), (13, true, 848), (14, true, 330), (15, true, 110), (16, true, 94), (17, true, 330), (18, true, 204), (19, true, 330), (20, true, 142), (21, true, 188), (22, true, 330), (23, true, 204), (24, true, 330), (25, true, 259), (27, true, 204), (28, true, 330), (29, true, 330), (30, true, 259), (31, true, 330), (32, true, 259), (33, true, 204), (34, true, 330), (35, true, 204), (36, true, 92), (37, true, 330), (38, true, 330), (39, true, 330), (40, true, 204), (41, true, 848), (42, true, 848), (43, true, 644), (44, true, 848), (45, true, 848), (46, true, 7402), (47, true, 1820), (48, true, 848), (49, true, 142), (50, true, 259), (52, true, 6742), (53, true, 518), (54, true, 7260), (55, true, 330), (56, true, 259), (57, true, 330), (58, true, 188), (59, true, 259), (60, true, 204), (61, true, 1114), (62, true, 894), (64, true, 330), (65, true, 204), (66, true, 92), (67, true, 330), (68, true, 330), (69, true, 330), (70, true, 204), (71, true, 259), (72, true, 330), (75, true, 777), (76, true, 204), (77, true, 92), (78, true, 259), (80, true, 330), (81, true, 330), (82, true, 259), (83, true, 259), (84, true, 259), (86, true, 330), (88, true, 259), (90, true, 777), (91, true, 204), (92, true, 92), (95, true, 422), (96, true, 92), (98, true, 204), (99, true, 92), (100, true, 242), (101, true, 368), (102, true, 330), (103, true, 330), (104, true, 330), (105, true, 204), (107, true, 92), (108, true, 167), (109, true, 722), (110, true, 518), (111, true, 848), (112, true, 644), (113, true, 518), (114, true, 204), (115, true, 126), (116, true, 4036), (117, true, 7402), (118, true, 848), (119, false, 188), (120, false, 472), (121, false, 7072), (122, false, 204), (123, false, 1114), (126, true, 1820), (127, false, 894), (128, true, 7778)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse19)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (26, true, 1), (30, true, 1), (32, true, 1), (36, true, 2), (42, true, 2), (43, true, 2), (48, true, 2), (50, true, 1), (51, true, 10), (56, true, 1), (59, true, 1), (63, true, 2), (66, true, 2), (71, true, 1), (73, true, 1), (74, true, 2), (77, true, 2), (79, true, 1), (84, true, 2), (85, true, 1), (87, true, 1), (89, true, 1), (90, true, 2), (93, true, 2), (94, true, 2), (97, true, 2), (99, true, 2), (101, true, 4), (106, true, 1), (109, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (116, true, 4), (118, true, 2), (127, true, 2), (128, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse19_subset r hr


end ProofLab.Erdos1011N41
