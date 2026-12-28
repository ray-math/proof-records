import ProofLab.Erdos1011N41S8L5R63J37T3Sparse71

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse71)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 8), (3, true, 2), (5, true, 10), (8, true, 8), (14, true, 8), (16, true, 2), (19, true, 8), (22, true, 50), (24, true, 50), (25, true, 48), (30, true, 2), (31, true, 2), (32, true, 8), (35, true, 8), (39, true, 10), (40, true, 10), (41, true, 8), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 8), (52, true, 2), (54, true, 2), (55, true, 4), (58, true, 8), (62, true, 1), (64, true, 10), (65, true, 2), (66, true, 2), (67, true, 8), (89, true, 10), (90, true, 18), (92, true, 10), (93, true, 4), (94, true, 50), (95, true, 50), (96, true, 2), (97, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse71)
    (cert := [(0, true, 192), (1, true, 168), (2, true, 24), (4, true, 4), (5, true, 184), (6, true, 4), (7, true, 8), (9, true, 24), (10, true, 8), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 16), (17, true, 16), (18, true, 16), (20, true, 32), (21, true, 16), (22, true, 1), (23, true, 1), (24, true, 1), (26, true, 184), (27, true, 175), (28, true, 175), (29, true, 16), (31, true, 176), (32, true, 176), (33, true, 16), (34, true, 16), (36, true, 28), (37, true, 4), (38, true, 16), (39, true, 208), (40, true, 184), (41, true, 184), (42, true, 169), (43, true, 176), (44, true, 176), (46, true, 183), (47, true, 183), (48, true, 2), (49, true, 169), (51, true, 2), (53, true, 16), (55, true, 168), (56, true, 16), (57, true, 16), (59, true, 32), (60, true, 16), (61, true, 1), (63, true, 83), (64, true, 200), (65, true, 184), (66, true, 168), (68, true, 8), (69, true, 16), (70, true, 16), (71, true, 16), (72, true, 32), (73, true, 16), (74, true, 16), (75, true, 16), (76, true, 16), (77, true, 32), (78, true, 16), (79, true, 16), (80, true, 16), (81, true, 16), (82, true, 32), (83, true, 16), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 208), (90, true, 368), (92, true, 352), (93, true, 352), (96, true, 197), (97, true, 534)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1196, false, 8), (1204, false, 8), (1220, false, 8), (1221, false, 8), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1260, false, 8), (1268, false, 8), (1284, false, 8), (1285, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1320, false, 8), (1324, false, 8), (1332, false, 8), (1348, false, 8), (1349, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse71_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
