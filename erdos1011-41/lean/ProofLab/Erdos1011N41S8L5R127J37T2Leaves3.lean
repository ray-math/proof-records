import ProofLab.Erdos1011N41S8L5R127J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse3)
    (cert := [(2, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (9, true, 4), (10, true, 1), (15, true, 12), (16, true, 8), (20, true, 4), (21, true, 4), (27, true, 4), (28, true, 3), (29, true, 1), (30, true, 3), (31, true, 1), (32, true, 1), (33, true, 3), (34, true, 12), (36, true, 1), (38, true, 1), (40, true, 2), (41, true, 3), (44, true, 3), (45, true, 2), (48, true, 2), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 2), (57, true, 4), (62, true, 1), (63, true, 1), (65, true, 3), (66, true, 4), (67, true, 4), (82, true, 12), (83, true, 4), (84, true, 4), (85, false, 4), (86, false, 8), (87, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse3)
    (cert := [(0, true, 466), (1, true, 334), (4, true, 454), (5, true, 748), (7, true, 460), (8, true, 44), (9, true, 454), (10, true, 104), (11, true, 6), (12, true, 12), (13, true, 18), (14, true, 282), (17, true, 460), (18, true, 742), (19, true, 472), (20, true, 460), (22, true, 12), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 12), (27, true, 460), (28, true, 290), (29, true, 104), (30, true, 290), (32, true, 126), (33, true, 290), (35, true, 126), (36, true, 104), (37, true, 6), (39, true, 104), (40, true, 306), (41, true, 252), (42, true, 6), (43, true, 12), (44, true, 290), (46, true, 82), (47, true, 44), (48, true, 126), (49, true, 12), (50, true, 126), (52, true, 126), (54, true, 82), (55, true, 44), (56, true, 12), (57, true, 394), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 63), (63, true, 104), (64, true, 60), (65, true, 34), (66, true, 466), (67, true, 454), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 12), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 12), (77, true, 12), (78, true, 6), (79, true, 6), (80, true, 6), (81, false, 282), (83, true, 460), (84, true, 460), (86, true, 1674)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1284, false, 6), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1316, false, 6), (1332, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
