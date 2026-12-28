import ProofLab.Erdos1011N41S8L5R125J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse2)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 15), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 12), (12, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 1), (25, true, 3), (27, true, 2), (28, true, 1), (29, true, 3), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (39, true, 2), (40, true, 2), (42, true, 4), (43, true, 1), (45, true, 3), (46, true, 1), (47, true, 2), (50, true, 1), (51, true, 3), (53, true, 3), (55, true, 1), (56, true, 4), (57, true, 5), (58, true, 3), (59, true, 16), (60, true, 4), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, false, 12), (80, false, 12), (81, true, 6)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1286, false, 1), (1288, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse2)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (18, true, 10), (19, true, 1), (20, true, 1), (22, true, 7), (26, true, 4), (27, true, 2), (32, true, 2), (36, true, 2), (37, true, 1), (38, true, 1), (40, true, 1), (41, true, 1), (42, true, 4), (44, true, 1), (45, true, 1), (48, true, 1), (49, true, 1), (52, true, 2), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (60, true, 1), (61, true, 1), (79, false, 10), (80, true, 1), (82, false, 9)])
    (bcert := [(110, false, 1), (118, false, 1), (236, false, 1), (238, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
