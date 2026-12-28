import ProofLab.Erdos1011N41S8L5R125J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (10, true, 2), (12, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 10), (30, true, 2), (35, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (47, true, 4), (50, true, 2), (53, true, 2), (55, true, 2), (58, true, 2), (59, true, 1), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (95, true, 2), (96, true, 2), (98, true, 2), (99, false, 10)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse3)
    (cert := [(0, true, 318), (1, true, 286), (2, true, 222), (3, true, 222), (4, true, 222), (5, true, 32), (6, true, 64), (7, true, 64), (8, true, 12), (9, true, 20), (10, true, 686), (11, true, 32), (12, true, 8), (13, true, 64), (14, true, 64), (15, true, 96), (16, true, 400), (17, true, 64), (18, true, 278), (19, true, 254), (20, true, 222), (21, true, 96), (22, true, 64), (23, true, 222), (24, true, 64), (25, true, 318), (26, true, 32), (28, true, 286), (29, true, 8), (31, true, 32), (32, true, 32), (33, true, 64), (34, true, 32), (35, true, 8), (36, true, 32), (37, true, 22), (38, true, 42), (39, true, 64), (40, true, 32), (42, true, 8), (43, true, 40), (46, true, 8), (48, true, 230), (49, true, 64), (50, true, 72), (51, true, 22), (52, true, 82), (54, true, 32), (56, true, 72), (57, true, 40), (60, true, 8), (61, true, 103), (62, true, 382), (63, true, 318), (64, true, 310), (65, true, 382), (66, true, 718), (67, true, 222), (68, true, 32), (69, true, 32), (70, true, 64), (71, true, 32), (72, true, 32), (73, true, 96), (74, true, 64), (75, true, 32), (76, true, 32), (77, true, 64), (78, true, 32), (79, true, 32), (80, true, 64), (81, true, 64), (82, true, 32), (83, true, 32), (84, true, 64), (85, true, 64), (86, true, 96), (87, true, 32), (88, true, 64), (89, true, 32), (90, true, 32), (91, true, 32), (92, true, 32), (93, true, 32), (94, true, 32), (95, true, 686), (96, true, 278), (97, false, 400), (98, true, 254), (99, true, 286)])
    (bcert := [(238, false, 284), (246, false, 30), (1126, false, 32), (1134, false, 32), (1142, false, 32), (1158, false, 32), (1190, false, 32), (1252, false, 32), (1253, false, 32), (1254, false, 32), (1256, false, 32), (1260, false, 32), (1268, false, 32), (1284, false, 32), (1285, false, 32), (1286, false, 32), (1316, false, 32), (1320, false, 32)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
