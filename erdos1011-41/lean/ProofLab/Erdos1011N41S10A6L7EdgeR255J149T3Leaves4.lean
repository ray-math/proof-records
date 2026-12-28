import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse4)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 8), (15, true, 6), (16, true, 8), (17, true, 8), (18, true, 6), (34, true, 6), (35, true, 8), (38, true, 2), (40, true, 4), (44, true, 78), (47, true, 6), (54, true, 14), (59, true, 6), (60, true, 6), (61, true, 2), (62, true, 6), (63, true, 6), (64, true, 2), (68, true, 14), (69, true, 6), (70, true, 6), (71, true, 2), (75, true, 8), (76, true, 6), (85, true, 6), (86, true, 2), (87, true, 6), (89, true, 14), (91, true, 14), (94, true, 28), (104, true, 7), (107, true, 6), (109, true, 6), (110, true, 4), (115, false, 2), (118, true, 4), (120, true, 6), (121, false, 78)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse4)
    (cert := [(0, true, 156), (1, true, 150), (2, true, 48), (3, true, 120), (4, true, 102), (5, true, 6), (6, true, 60), (7, true, 108), (8, true, 156), (9, true, 90), (10, true, 156), (11, true, 114), (14, true, 150), (15, true, 150), (17, true, 150), (18, true, 156), (19, true, 150), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 24), (26, true, 24), (27, true, 24), (28, true, 24), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 50), (36, true, 6), (37, true, 6), (39, true, 6), (40, true, 156), (41, true, 24), (42, true, 156), (43, true, 24), (45, true, 106), (46, true, 24), (47, true, 150), (48, true, 84), (49, true, 24), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 50), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 132), (60, true, 42), (62, true, 96), (63, true, 78), (65, true, 36), (66, true, 12), (67, true, 50), (69, true, 132), (70, true, 42), (72, true, 48), (73, true, 48), (74, true, 24), (75, true, 72), (76, true, 108), (77, true, 54), (78, true, 6), (79, true, 54), (80, true, 24), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 50), (88, true, 50), (90, true, 50), (92, true, 100), (93, true, 100), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 6), (103, true, 24), (105, true, 50), (106, true, 1), (107, true, 156), (108, true, 36), (109, true, 156), (110, true, 42), (111, true, 48), (112, true, 6), (113, false, 6), (114, false, 6), (115, false, 6), (116, false, 6), (117, false, 6), (118, true, 156), (119, true, 156), (120, true, 234), (121, true, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
