import ProofLab.Erdos1011N41S8L5R125J37T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse10)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (15, true, 2), (20, true, 2), (21, true, 2), (22, true, 6), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (38, true, 2), (48, true, 2), (53, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse10)
    (cert := [(0, true, 38), (1, true, 2), (2, true, 36), (3, true, 30), (4, true, 6), (5, true, 26), (9, true, 6), (10, true, 6), (11, true, 34), (12, true, 4), (13, true, 32), (14, true, 38), (15, true, 70), (16, true, 6), (17, true, 2), (18, true, 4), (19, true, 12), (20, true, 26), (21, true, 32), (23, true, 26), (25, true, 6), (26, true, 26), (27, true, 38), (28, true, 26), (30, true, 6), (33, true, 26), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 26), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 2), (43, true, 4), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (54, true, 13), (55, true, 66), (56, true, 32), (57, true, 26), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, false, 12), (84, false, 34), (85, false, 4), (86, true, 140), (87, true, 38), (88, true, 32), (89, true, 26), (90, true, 26)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1300, false, 6), (1316, false, 6), (1324, false, 6), (1332, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
