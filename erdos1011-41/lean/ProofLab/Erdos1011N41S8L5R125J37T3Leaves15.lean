import ProofLab.Erdos1011N41S8L5R125J37T3Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse15)
    (cert := [(0, true, 7), (3, true, 1), (4, true, 6), (5, true, 2), (7, true, 7), (8, true, 5), (9, true, 5), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 3), (17, true, 2), (18, true, 2), (19, true, 5), (20, true, 7), (21, true, 27), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 5), (30, true, 1), (31, true, 3), (32, true, 8), (33, true, 1), (34, true, 17), (38, true, 9), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 3), (43, true, 4), (44, true, 2), (45, true, 3), (46, true, 4), (47, true, 1), (48, true, 4), (49, true, 2), (50, true, 6), (53, true, 6), (54, true, 2), (55, true, 2), (56, true, 6), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 1), (61, true, 2), (64, true, 7), (65, true, 8), (66, true, 5), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 12), (84, false, 27), (85, true, 5), (86, false, 20)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1292, false, 2), (1316, false, 2), (1324, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse15)
    (cert := [(0, true, 44), (1, true, 6), (2, true, 6), (3, true, 38), (4, true, 39), (6, true, 33), (7, true, 44), (8, true, 44), (11, true, 5), (12, true, 5), (13, true, 11), (16, true, 5), (19, true, 44), (20, true, 44), (21, true, 5), (29, true, 44), (30, true, 11), (31, true, 5), (32, true, 14), (33, true, 35), (35, true, 44), (36, true, 29), (37, true, 20), (39, true, 11), (40, true, 11), (41, true, 11), (42, true, 22), (43, true, 33), (45, true, 5), (47, true, 10), (48, true, 39), (50, true, 6), (51, true, 4), (52, true, 10), (56, true, 16), (60, true, 5), (62, true, 3), (63, true, 14), (64, true, 44), (65, true, 33), (66, true, 38), (83, true, 88), (84, false, 5), (85, true, 44), (86, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
