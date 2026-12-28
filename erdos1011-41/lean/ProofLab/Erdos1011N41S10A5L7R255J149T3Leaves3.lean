import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(889, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(889, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse3)
    (cert := [(0, true, 24), (1, true, 6), (2, true, 6), (4, true, 6), (6, true, 6), (11, true, 6), (12, true, 24), (15, true, 6), (16, true, 6), (17, true, 4), (18, true, 6), (19, true, 2), (20, true, 6), (21, true, 18), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (36, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (53, true, 2), (58, true, 18), (60, true, 6), (70, true, 8), (71, true, 4), (72, true, 4), (73, true, 4), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 24), (79, true, 24), (80, true, 24), (81, true, 6), (82, true, 4), (83, true, 4), (86, true, 4), (89, true, 4), (91, true, 2), (92, true, 4), (93, true, 4), (96, true, 2), (100, true, 6), (101, true, 6), (104, true, 6), (110, true, 2), (111, true, 1), (112, true, 18), (113, true, 18), (114, true, 24), (115, true, 18), (120, false, 4), (121, false, 4), (122, true, 4), (126, true, 18), (127, true, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse3)
    (cert := [(0, true, 306), (3, true, 286), (4, true, 166), (5, true, 286), (7, true, 306), (8, true, 126), (9, true, 238), (10, true, 20), (12, true, 180), (13, true, 286), (14, true, 186), (16, true, 306), (19, true, 286), (20, true, 286), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 48), (28, true, 48), (29, true, 48), (30, true, 48), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 286), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 286), (46, true, 48), (47, true, 48), (48, true, 48), (49, true, 258), (50, true, 286), (51, true, 524), (52, true, 258), (53, true, 48), (54, true, 238), (55, true, 20), (56, true, 20), (57, true, 20), (59, true, 286), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 258), (70, true, 76), (71, true, 210), (72, true, 124), (74, true, 96), (75, true, 286), (82, true, 104), (84, true, 230), (85, true, 96), (87, true, 38), (88, true, 58), (90, true, 48), (92, true, 58), (93, true, 276), (94, true, 20), (95, true, 48), (97, true, 20), (98, true, 20), (99, true, 20), (100, true, 286), (102, true, 286), (103, true, 286), (105, true, 20), (106, true, 20), (107, true, 20), (108, true, 20), (109, true, 20), (110, true, 48), (111, true, 95), (112, true, 20), (113, true, 140), (114, true, 120), (115, true, 306), (116, true, 286), (117, true, 20), (118, true, 286), (120, false, 96), (121, false, 96), (122, true, 258), (123, false, 258), (124, true, 1068)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
