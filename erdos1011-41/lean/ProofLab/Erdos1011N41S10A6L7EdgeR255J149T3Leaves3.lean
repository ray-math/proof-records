import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse3)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 3), (15, true, 1), (16, true, 3), (17, true, 3), (18, true, 1), (19, true, 18), (40, true, 4), (45, true, 2), (47, true, 22), (61, true, 2), (62, true, 1), (63, true, 1), (70, true, 23), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 1), (76, true, 1), (77, true, 2), (81, true, 4), (83, true, 1), (84, true, 1), (85, true, 2), (92, true, 3), (93, true, 1), (98, true, 4), (100, true, 4), (103, true, 1), (104, true, 3), (105, true, 8), (115, true, 2), (118, true, 1), (119, true, 1), (120, true, 1), (121, true, 3), (122, true, 1), (126, false, 2), (129, true, 22), (134, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse3)
    (cert := [(0, true, 504), (1, true, 768), (2, true, 801), (3, true, 240), (4, true, 27), (5, true, 18), (6, true, 297), (7, true, 288), (8, true, 561), (9, true, 204), (10, true, 570), (11, true, 801), (12, true, 669), (14, true, 1089), (15, true, 768), (17, true, 1089), (18, true, 801), (19, true, 801), (20, true, 33), (21, true, 33), (22, true, 33), (23, true, 33), (24, true, 33), (25, true, 33), (26, true, 33), (27, true, 33), (28, true, 144), (29, true, 144), (30, true, 33), (31, true, 144), (32, true, 33), (33, true, 33), (34, true, 144), (35, true, 33), (36, true, 33), (37, true, 33), (38, true, 33), (39, true, 33), (41, true, 176), (42, true, 33), (43, true, 33), (44, true, 33), (45, true, 288), (46, true, 33), (47, true, 801), (48, true, 144), (49, true, 768), (50, true, 144), (51, true, 592), (52, true, 33), (53, true, 144), (54, true, 33), (55, true, 768), (56, true, 33), (57, true, 33), (58, true, 33), (59, true, 33), (60, true, 33), (63, true, 176), (64, true, 33), (65, true, 33), (66, true, 33), (67, true, 33), (68, true, 33), (69, true, 33), (71, true, 801), (72, true, 384), (73, true, 528), (75, true, 288), (76, true, 624), (78, true, 240), (79, true, 48), (80, true, 33), (82, true, 176), (83, true, 624), (84, true, 288), (86, true, 96), (87, true, 192), (88, true, 33), (89, true, 33), (90, true, 288), (91, true, 144), (92, true, 912), (94, true, 321), (95, true, 321), (96, true, 177), (97, true, 33), (99, true, 176), (101, true, 176), (102, true, 33), (103, true, 176), (106, true, 64), (107, true, 880), (108, true, 33), (109, true, 33), (110, true, 33), (111, true, 33), (112, true, 33), (113, true, 33), (114, true, 144), (116, true, 176), (117, true, 64), (118, true, 768), (119, true, 801), (120, true, 750), (121, true, 387), (122, true, 768), (123, true, 33), (124, false, 33), (126, false, 288), (127, false, 33), (129, true, 801), (130, true, 768), (131, false, 33), (132, true, 592), (133, true, 624), (134, true, 801)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
