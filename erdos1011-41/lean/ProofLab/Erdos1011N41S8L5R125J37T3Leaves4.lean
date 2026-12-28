import ProofLab.Erdos1011N41S8L5R125J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse4)
    (cert := [(0, true, 5), (1, true, 25), (2, true, 17), (3, true, 9), (4, true, 13), (5, true, 11), (6, true, 2), (7, true, 13), (8, true, 21), (9, true, 5), (10, true, 2), (11, true, 10), (12, true, 4), (13, true, 31), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 13), (22, true, 13), (24, true, 5), (25, true, 21), (26, true, 4), (27, true, 13), (28, true, 13), (29, true, 194), (31, true, 26), (32, true, 30), (33, true, 26), (34, true, 52), (36, true, 2), (37, true, 4), (39, true, 10), (40, true, 2), (41, true, 25), (42, true, 16), (43, true, 21), (44, true, 4), (45, true, 4), (46, true, 2), (47, true, 4), (48, true, 2), (49, true, 30), (50, true, 2), (51, true, 3), (52, true, 1), (53, true, 6), (54, true, 10), (55, true, 6), (56, true, 13), (57, true, 23), (58, true, 18), (59, true, 13), (60, true, 4), (61, true, 10), (62, true, 10), (63, true, 4), (64, true, 2), (65, true, 4), (66, true, 2), (67, true, 10), (68, true, 2), (69, true, 4), (70, true, 4), (71, true, 2), (72, true, 4), (73, true, 2), (74, true, 4), (75, true, 2), (76, true, 4), (77, true, 6), (78, true, 10), (79, true, 6), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 2), (84, true, 2), (85, false, 8), (86, false, 31), (87, true, 36), (89, true, 4), (91, false, 2), (92, false, 194)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1256, false, 4), (1260, false, 4), (1268, false, 4), (1284, false, 4), (1285, false, 2), (1288, false, 2), (1316, false, 4), (1324, false, 4), (1332, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse4)
    (cert := [(4, true, 1), (23, true, 1), (26, true, 1), (30, true, 2), (35, true, 1), (38, true, 1), (88, true, 1), (89, true, 1), (90, false, 1), (91, false, 1), (92, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
