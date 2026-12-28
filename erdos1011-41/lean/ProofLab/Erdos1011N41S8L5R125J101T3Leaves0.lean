import ProofLab.Erdos1011N41S8L5R125J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 2), (4, true, 38), (5, true, 6), (6, true, 16), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 36), (15, true, 2), (16, true, 16), (19, true, 2), (20, true, 2), (22, true, 20), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 4), (31, true, 2), (33, true, 2), (34, true, 4), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (45, true, 2), (47, true, 2), (49, true, 4), (50, true, 2), (51, true, 4), (52, true, 4), (54, true, 2), (55, true, 4), (56, true, 4), (57, true, 1), (58, true, 4), (59, true, 4), (60, true, 6), (61, true, 40), (62, true, 20), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (85, true, 2), (86, false, 20), (87, false, 36), (88, false, 4), (89, false, 2), (91, false, 18)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1190, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1286, false, 2), (1288, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 92), (1, true, 92), (2, true, 20), (3, true, 22), (4, true, 216), (7, true, 10), (8, true, 30), (9, true, 30), (11, true, 12), (12, true, 20), (13, true, 12), (14, true, 196), (15, true, 30), (17, true, 98), (18, true, 40), (20, true, 12), (21, true, 20), (22, true, 352), (23, true, 30), (24, true, 20), (26, true, 60), (27, true, 30), (28, true, 30), (29, true, 30), (30, true, 12), (31, true, 30), (32, true, 58), (33, true, 20), (35, true, 12), (36, true, 32), (37, true, 30), (38, true, 20), (39, true, 12), (40, true, 12), (41, true, 32), (42, true, 30), (43, true, 8), (44, true, 20), (45, true, 2), (46, true, 8), (47, true, 2), (48, true, 20), (49, true, 60), (51, true, 50), (53, true, 30), (54, true, 12), (55, true, 42), (56, true, 62), (57, true, 15), (58, true, 72), (59, true, 42), (60, true, 72), (61, true, 268), (62, true, 92), (63, true, 20), (64, true, 12), (65, true, 20), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 20), (75, true, 20), (77, true, 20), (81, true, 20), (82, true, 20), (83, true, 20), (84, true, 20), (86, false, 352), (87, false, 216), (88, false, 12), (90, false, 58), (91, true, 138)])
    (bcert := [(1126, false, 20), (1134, false, 20), (1142, false, 20), (1158, false, 20), (1190, false, 20), (1222, false, 20), (1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1257, false, 20), (1260, false, 20), (1262, false, 20), (1268, false, 20), (1270, false, 20), (1284, false, 20), (1286, false, 20), (1316, false, 20), (1318, false, 20), (1348, false, 20), (1350, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
