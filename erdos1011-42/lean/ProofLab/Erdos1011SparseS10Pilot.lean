import ProofLab.Erdos1011PricingLPSparse

set_option maxRecDepth 65536 in
def erdos1011SparseS10PilotRows : List Erdos1011Row :=
  [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
  ⟨[(13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩,
  ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩,
  ⟨[(24, (1 : Int)), (249, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(48, (1 : Int)), (377, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(48, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(78, (1 : Int)), (501, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(79, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(8, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(8, (1 : Int)), (885, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
  ⟨[(249, (2 : Int)), (366, (2 : Int)), (377, (2 : Int)), (396, (2 : Int)), (428, (2 : Int)), (489, (2 : Int)), (493, (2 : Int)), (501, (2 : Int)), (504, (2 : Int)), (622, (2 : Int)), (633, (2 : Int)), (652, (2 : Int)), (684, (2 : Int)), (745, (2 : Int)), (749, (2 : Int)), (757, (2 : Int)), (760, (2 : Int)), (870, (2 : Int)), (873, (2 : Int)), (877, (2 : Int)), (878, (4 : Int)), (885, (2 : Int)), (888, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (932, (2 : Int)), (940, (4 : Int)), (997, (2 : Int)), (1000, (2 : Int)), (1004, (2 : Int)), (1012, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (4 : Int)⟩,
  ⟨[(366, (2 : Int)), (396, (2 : Int)), (428, (2 : Int)), (622, (2 : Int)), (652, (2 : Int)), (684, (2 : Int)), (870, (2 : Int)), (878, (4 : Int)), (900, (2 : Int)), (908, (4 : Int)), (932, (2 : Int)), (940, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-26 : Int)⟩,
  ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
  ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
theorem erdos1011SparseS10PilotRows_eq : erdos1011SparseS10PilotRows = erdos1011LPSelectRows (erdos1011LPRows 10 7 4 73 21 0 247 149 2) [0, 3, 5, 36, 38, 39, 49, 64, 85, 100, 110, 137, 155, 258, 358, 380, 404, 405, 431, 433, 479, 485, 488, 507, 508, 519, 606, 627, 628, 652, 653, 680, 724, 727, 733, 755, 769, 770, 844, 852, 861, 862, 869, 870, 873, 880, 895, 900, 929, 930, 933, 934, 951, 953, 969, 970, 983, 984, 989, 997, 1000, 1106, 1108, 1248, 1251, 1252, 1253] := by
  decide +kernel

theorem erdos1011_sparse_s10a4l7_R247J149t2_pilot (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 73 21 0 247 149 2 ++ [], r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 73 21 0 247 149 2 ++ [], ∀ p ∈ r.coeffs, p.1 < 4096) : False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011SparseS10PilotRows) (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 270), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 40), (8, true, 270), (9, true, 90), (10, true, 90), (11, true, 180), (12, true, 54), (13, true, 50), (14, true, 144), (15, true, 50), (16, true, 18), (17, true, 126), (18, true, 90), (19, true, 54), (20, true, 50), (21, true, 10), (22, true, 40), (23, true, 10), (24, true, 40), (25, true, 50), (26, true, 144), (27, true, 30), (28, true, 20), (29, true, 126), (30, true, 18), (31, true, 144), (32, true, 10), (33, true, 40), (34, true, 50), (35, true, 50), (36, true, 20), (37, true, 30), (38, true, 144), (39, true, 50), (40, true, 30), (41, true, 20), (42, true, 126), (43, true, 126), (44, true, 36), (45, true, 50), (46, true, 50), (47, true, 144), (48, true, 252), (49, true, 36), (50, true, 90), (51, true, 54), (52, true, 252), (53, true, 36), (54, true, 20), (55, true, 30), (56, true, 40), (57, true, 10), (58, true, 50), (59, true, 30), (60, true, 20), (61, true, 25), (62, true, 47), (63, true, 90), (64, true, 90), (65, true, 90), (66, true, 90)]) (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011SparseS10PilotRows_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

#print axioms erdos1011_sparse_s10a4l7_R247J149t2_pilot
