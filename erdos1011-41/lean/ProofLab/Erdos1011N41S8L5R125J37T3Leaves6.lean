import ProofLab.Erdos1011N41S8L5R125J37T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse6)
    (cert := [(0, true, 26), (3, true, 12), (4, true, 29), (5, true, 23), (6, true, 17), (9, true, 20), (13, true, 2), (14, true, 7), (15, true, 3), (16, true, 52), (18, true, 2), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 2), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 20), (30, true, 6), (32, true, 20), (33, true, 23), (34, true, 20), (38, true, 3), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 2), (44, true, 3), (45, true, 1), (46, true, 7), (47, true, 1), (48, true, 29), (49, true, 26), (50, true, 26), (51, true, 3), (52, true, 3), (53, true, 2), (54, true, 3), (55, true, 1), (58, true, 3), (59, true, 2), (60, true, 3), (61, true, 4), (62, true, 7), (63, true, 4), (65, true, 10), (66, true, 27), (67, true, 28), (68, true, 20), (69, true, 3), (70, true, 7), (71, true, 7), (72, true, 3), (73, true, 2), (74, true, 3), (75, true, 1), (76, true, 7), (77, true, 1), (78, true, 3), (79, true, 3), (80, true, 2), (81, true, 3), (82, true, 1), (83, true, 3), (84, true, 2), (85, true, 3), (86, true, 4), (87, true, 7), (88, true, 4), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 1), (93, true, 2), (94, false, 6), (95, false, 52), (96, true, 61), (97, true, 6), (98, true, 23), (99, true, 40), (100, true, 20)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1256, false, 3), (1260, false, 3), (1268, false, 3), (1284, false, 3), (1285, false, 1), (1288, false, 2), (1316, false, 3), (1324, false, 3), (1332, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse6)
    (cert := [(1, true, 1), (2, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (17, true, 2), (19, true, 1), (28, true, 8), (29, true, 2), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 4), (48, true, 1), (50, true, 1), (56, true, 1), (57, true, 1), (64, true, 1), (67, true, 1), (68, true, 1), (95, true, 2), (97, false, 1), (99, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
