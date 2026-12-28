import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse3)
    (cert := [(0, true, 10), (2, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 4), (15, true, 5), (18, true, 4), (20, true, 5), (21, true, 5), (23, true, 4), (24, true, 4), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 10), (30, true, 4), (31, true, 10), (32, true, 10), (36, true, 40), (37, true, 5), (38, true, 16), (40, true, 4), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (46, true, 24), (47, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (53, true, 14), (56, true, 5), (58, true, 4), (60, true, 4), (61, true, 5), (63, true, 10), (64, true, 4), (66, true, 4), (68, true, 14), (69, true, 5), (71, true, 10), (72, true, 5), (75, true, 5), (76, true, 5), (77, true, 10), (78, true, 4), (79, true, 4), (80, true, 2), (81, true, 12), (82, true, 4), (83, true, 2), (84, true, 10), (85, true, 2), (86, true, 4), (87, true, 14), (88, true, 14), (89, true, 4), (90, true, 1), (91, true, 10), (92, true, 6), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 20), (105, true, 10), (106, false, 40), (108, false, 16), (109, false, 24), (112, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 2), (16, true, 5), (17, true, 2), (19, true, 5), (21, true, 5), (22, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (29, true, 4), (30, true, 8), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 20), (37, true, 5), (39, true, 2), (41, true, 10), (43, true, 5), (45, true, 5), (46, true, 20), (47, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 10), (57, true, 5), (59, true, 2), (60, true, 2), (61, true, 10), (62, true, 5), (64, true, 2), (65, true, 2), (67, true, 12), (70, true, 5), (73, true, 10), (74, true, 5), (75, true, 5), (76, true, 10), (77, true, 5), (78, true, 2), (79, true, 2), (81, true, 12), (82, true, 2), (83, true, 4), (85, true, 8), (86, true, 2), (87, true, 12), (88, true, 12), (89, true, 2), (90, true, 3), (92, true, 10), (94, true, 8), (95, true, 10), (97, true, 30), (105, true, 10), (106, false, 20), (109, false, 20), (113, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
