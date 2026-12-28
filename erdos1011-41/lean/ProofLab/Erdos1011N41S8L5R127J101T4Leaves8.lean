import ProofLab.Erdos1011N41S8L5R127J101T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse8)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 1), (3, true, 2), (5, true, 2), (6, true, 2), (9, true, 32), (10, true, 8), (14, true, 2), (17, true, 2), (19, true, 24), (20, true, 4), (21, true, 2), (22, true, 2), (24, true, 1), (25, true, 1), (30, true, 10), (31, true, 2), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 1), (42, true, 1), (44, true, 1), (48, true, 1), (50, true, 2), (51, true, 3), (52, true, 2), (54, true, 2), (55, true, 4), (56, true, 1), (57, true, 3), (58, true, 26), (60, true, 1), (62, true, 1), (63, true, 2), (64, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (71, true, 1), (72, true, 2), (73, true, 3), (74, true, 2), (75, true, 1), (80, true, 1), (81, true, 1), (83, true, 1), (86, false, 26), (88, true, 2), (90, true, 13), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 2), (95, false, 2), (96, true, 32), (97, false, 10)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1284, false, 1), (1292, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1321, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse8)
    (cert := [(0, true, 27), (1, true, 32), (2, true, 21), (3, true, 20), (4, true, 6), (5, true, 4), (6, true, 2), (7, true, 5), (8, true, 17), (11, true, 36), (12, true, 49), (13, true, 6), (15, true, 5), (16, true, 5), (18, true, 12), (19, true, 26), (20, true, 6), (21, true, 2), (22, true, 4), (23, true, 18), (24, true, 21), (25, true, 18), (26, true, 7), (27, true, 6), (28, true, 5), (29, true, 18), (30, true, 26), (32, true, 3), (33, true, 24), (34, true, 3), (36, true, 1), (37, true, 2), (38, true, 22), (39, true, 4), (41, true, 5), (43, true, 3), (45, true, 18), (46, true, 4), (47, true, 4), (49, true, 9), (50, true, 2), (51, true, 3), (52, true, 2), (53, true, 9), (54, true, 28), (55, true, 25), (56, true, 25), (57, true, 28), (58, true, 49), (59, true, 18), (60, true, 3), (61, true, 3), (63, true, 1), (64, true, 2), (65, true, 4), (66, true, 5), (68, true, 3), (69, true, 4), (70, true, 4), (71, true, 9), (72, true, 2), (73, true, 3), (74, true, 2), (76, true, 1), (77, true, 3), (78, true, 2), (79, true, 1), (82, true, 2), (84, true, 1), (85, true, 2), (86, false, 28), (88, true, 4), (90, true, 11), (91, true, 21), (93, true, 24), (94, true, 22), (95, false, 24), (97, true, 85)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 1), (1260, false, 3), (1268, false, 3), (1270, false, 2), (1284, false, 3), (1285, false, 3), (1286, false, 3), (1288, false, 1), (1289, false, 1), (1316, false, 3), (1320, false, 2), (1332, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
