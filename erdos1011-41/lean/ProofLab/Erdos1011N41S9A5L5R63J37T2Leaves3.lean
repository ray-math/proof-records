import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 174), (1, true, 90), (2, true, 300), (3, true, 132), (7, true, 300), (8, true, 216), (9, true, 42), (10, true, 180), (11, true, 300), (13, true, 258), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 120), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 120), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 52), (31, true, 120), (33, true, 52), (34, true, 6), (35, true, 52), (37, true, 120), (38, true, 6), (39, true, 120), (40, true, 300), (41, true, 60), (42, true, 60), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 1260), (49, true, 1140), (50, true, 6), (51, true, 6), (52, true, 120), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 306), (58, true, 52), (59, true, 120), (60, true, 52), (61, true, 6), (62, true, 300), (63, true, 1132), (64, true, 248), (65, true, 300), (66, true, 306), (67, true, 306), (68, true, 120), (69, true, 6), (70, true, 120), (71, true, 420), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 1190), (77, true, 884), (79, true, 120), (80, true, 52), (81, true, 6), (82, true, 52), (83, true, 120), (84, true, 6), (85, true, 120), (86, true, 360), (87, true, 60), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 120), (93, true, 352), (95, true, 120), (96, true, 420), (97, true, 248), (98, true, 104), (99, true, 6), (101, true, 202), (102, true, 150), (104, true, 120), (105, true, 420), (106, true, 6), (107, true, 420), (108, true, 6), (111, true, 11), (112, true, 41), (113, true, 98), (114, true, 306), (115, true, 306), (116, true, 300), (117, true, 6), (118, false, 1260), (120, false, 1140), (122, true, 306), (123, true, 1980), (124, true, 560), (125, true, 1190), (126, false, 936)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 4), (4, true, 4), (5, true, 24), (6, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (17, true, 2), (24, true, 2), (30, true, 4), (31, true, 2), (32, true, 4), (36, true, 4), (37, true, 2), (39, true, 2), (40, true, 4), (43, true, 2), (48, true, 20), (49, true, 18), (52, true, 2), (57, true, 24), (58, true, 4), (59, true, 2), (60, true, 4), (62, true, 24), (63, true, 20), (64, true, 20), (65, true, 24), (66, true, 4), (67, true, 4), (68, true, 2), (70, true, 2), (71, true, 6), (76, true, 24), (78, true, 24), (79, true, 2), (80, true, 4), (82, true, 4), (83, true, 2), (85, true, 2), (86, true, 6), (92, true, 2), (94, true, 8), (95, true, 2), (96, true, 6), (97, true, 8), (100, true, 20), (102, true, 8), (103, true, 4), (104, true, 2), (105, true, 6), (107, true, 6), (109, true, 1), (110, true, 1), (114, true, 4), (116, true, 4), (118, false, 20), (119, false, 24), (120, false, 18), (122, true, 24), (123, true, 88), (124, true, 4), (125, true, 24), (126, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
