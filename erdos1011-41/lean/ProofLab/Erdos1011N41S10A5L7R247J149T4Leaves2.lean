import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 80), (3, true, 80), (4, true, 70), (6, true, 80), (7, true, 20), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 10), (12, true, 26), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 35), (18, true, 26), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 35), (23, true, 10), (24, true, 50), (25, true, 70), (26, true, 35), (30, true, 18), (31, true, 8), (32, true, 26), (33, true, 26), (34, true, 26), (35, true, 26), (36, true, 70), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (47, true, 390), (48, true, 35), (49, true, 148), (50, true, 26), (51, true, 10), (53, true, 25), (54, true, 10), (55, true, 10), (56, true, 20), (57, true, 15), (58, true, 10), (59, true, 80), (60, true, 45), (61, true, 80), (62, true, 35), (63, true, 162), (64, true, 26), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 96), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 35), (79, true, 26), (80, true, 26), (81, true, 80), (82, true, 25), (83, true, 26), (84, true, 26), (85, true, 96), (86, true, 30), (87, true, 5), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 45), (92, true, 25), (93, true, 35), (94, true, 10), (96, true, 35), (97, true, 10), (98, true, 80), (100, true, 15), (101, true, 26), (103, true, 26), (104, true, 96), (105, true, 26), (106, true, 24), (107, true, 42), (108, true, 30), (109, true, 26), (110, true, 96), (111, true, 96), (112, true, 10), (113, true, 10), (114, true, 10), (115, true, 8), (116, true, 2), (117, true, 10), (118, true, 26), (119, true, 9), (120, true, 80), (121, true, 54), (122, true, 80), (123, true, 80), (124, true, 70), (125, true, 10), (126, true, 120), (135, true, 25), (136, false, 390), (138, false, 148), (139, false, 162), (140, false, 120), (141, true, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 20), (10, true, 10), (12, true, 4), (17, true, 5), (18, true, 4), (22, true, 5), (26, true, 5), (27, true, 10), (28, true, 20), (29, true, 10), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 6), (37, true, 8), (46, true, 10), (47, true, 40), (48, true, 5), (49, true, 22), (50, true, 4), (52, true, 5), (53, true, 5), (57, true, 5), (62, true, 5), (63, true, 18), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 4), (69, true, 14), (78, true, 5), (79, true, 4), (80, true, 4), (81, true, 10), (82, true, 5), (83, true, 4), (84, true, 4), (85, true, 14), (87, true, 5), (91, true, 5), (92, true, 5), (93, true, 5), (95, true, 5), (98, true, 5), (99, true, 10), (101, true, 4), (102, true, 2), (103, true, 2), (104, true, 14), (105, true, 4), (106, true, 4), (108, true, 10), (109, true, 4), (110, true, 14), (111, true, 14), (118, true, 4), (119, true, 1), (121, true, 6), (122, true, 10), (123, true, 20), (124, true, 10), (127, true, 40), (131, false, 10), (135, true, 10), (136, false, 40), (138, false, 22), (139, false, 18), (141, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
