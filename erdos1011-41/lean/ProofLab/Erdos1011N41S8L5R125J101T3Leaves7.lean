import ProofLab.Erdos1011N41S8L5R125J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse7)
    (cert := [(0, true, 45), (1, true, 5), (2, true, 163), (3, true, 14), (4, true, 26), (5, true, 28), (6, true, 28), (7, true, 12), (8, true, 7), (9, true, 7), (10, true, 137), (12, true, 12), (13, true, 12), (14, true, 19), (15, true, 12), (16, true, 38), (17, true, 26), (18, true, 28), (19, true, 1), (20, true, 41), (21, true, 26), (22, true, 10), (23, true, 32), (24, true, 86), (26, true, 48), (29, true, 12), (30, true, 7), (31, true, 24), (33, true, 7), (34, true, 7), (38, true, 14), (40, true, 14), (41, true, 2), (42, true, 24), (43, true, 7), (44, true, 33), (46, true, 21), (47, true, 7), (49, true, 57), (50, true, 45), (51, true, 45), (52, true, 170), (53, true, 45), (54, true, 14), (55, true, 12), (56, true, 12), (57, true, 7), (58, true, 7), (59, true, 12), (60, true, 19), (61, true, 12), (62, true, 7), (63, true, 7), (64, true, 7), (65, true, 12), (66, true, 7), (67, true, 19), (68, true, 7), (69, true, 7), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 38), (74, true, 26), (75, true, 86), (77, false, 149), (78, false, 48), (79, true, 24)])
    (bcert := [(108, false, 14), (116, false, 14), (244, false, 2), (1126, false, 12), (1134, false, 12), (1142, false, 12), (1158, false, 12), (1190, false, 12), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1268, false, 12), (1272, false, 5), (1284, false, 12), (1285, false, 12), (1286, false, 12), (1288, false, 12), (1289, false, 12), (1300, false, 5), (1304, false, 5), (1316, false, 12), (1318, false, 12), (1324, false, 12), (1332, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse7)
    (cert := [(0, true, 2), (2, true, 12), (4, true, 10), (5, true, 2), (6, true, 2), (10, true, 10), (11, true, 2), (17, true, 2), (18, true, 2), (20, true, 4), (21, true, 2), (23, true, 2), (24, true, 10), (25, true, 2), (27, true, 10), (28, true, 4), (32, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 8), (40, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (48, true, 1), (49, true, 2), (51, true, 2), (52, true, 12), (53, true, 10), (54, true, 2), (74, true, 2), (75, true, 10), (76, false, 8), (77, false, 10), (78, true, 14)])
    (bcert := [(246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
