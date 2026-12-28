import ProofLab.Erdos1011N41S8L5R125J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (12, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (23, true, 2), (25, true, 2), (27, true, 12), (29, true, 2), (32, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (42, true, 4), (44, true, 2), (45, true, 2), (49, true, 2), (51, true, 2), (52, true, 1), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (82, true, 2), (83, true, 2), (84, false, 12)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse1)
    (cert := [(0, true, 9), (1, true, 15), (2, true, 80), (3, true, 16), (4, true, 20), (5, true, 16), (6, true, 16), (7, true, 4), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 56), (12, true, 1), (13, true, 4), (14, true, 4), (15, true, 8), (16, true, 4), (17, true, 24), (18, true, 20), (19, true, 16), (20, true, 8), (21, true, 4), (22, true, 4), (23, true, 16), (24, true, 8), (25, true, 20), (26, true, 4), (28, true, 23), (29, true, 1), (30, true, 4), (31, true, 4), (32, true, 1), (33, true, 4), (34, true, 4), (35, true, 8), (36, true, 4), (38, true, 1), (39, true, 1), (41, true, 1), (43, true, 17), (44, true, 1), (46, true, 5), (47, true, 4), (48, true, 9), (50, true, 5), (53, true, 1), (54, true, 7), (55, true, 32), (56, true, 28), (57, true, 23), (58, true, 76), (59, true, 28), (60, true, 16), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 8), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 8), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 8), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, false, 60), (82, true, 24), (83, true, 20), (84, true, 23)])
    (bcert := [(238, false, 16), (1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1190, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1316, false, 4), (1317, false, 4), (1348, false, 4), (1349, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
