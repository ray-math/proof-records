import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 20), (24, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (30, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (39, true, 20), (40, true, 5), (41, true, 5), (43, true, 6), (44, true, 6), (45, true, 3), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 1), (50, true, 11), (51, true, 5), (52, true, 5), (53, true, 5), (55, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (62, true, 10), (64, true, 20), (66, true, 5), (68, true, 5), (70, true, 10), (71, true, 10), (73, true, 10), (74, true, 20), (76, true, 5), (78, true, 5), (79, true, 10), (81, true, 10), (82, true, 20), (83, true, 5), (86, true, 5), (87, true, 10), (91, true, 20), (93, true, 5), (95, true, 20), (97, true, 5), (99, true, 5), (100, true, 5), (101, true, 10), (103, true, 10), (105, true, 5), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (110, false, 5), (112, false, 165), (113, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse0)
    (cert := [(0, true, 20), (1, true, 10), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 15), (13, true, 20), (14, true, 10), (15, true, 10), (16, true, 10), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (23, true, 40), (24, true, 10), (25, true, 100), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 20), (31, true, 20), (33, true, 20), (35, true, 20), (37, true, 20), (38, true, 40), (40, true, 10), (42, true, 10), (43, true, 12), (44, true, 12), (45, true, 6), (46, true, 10), (47, true, 10), (48, true, 10), (50, true, 20), (51, true, 12), (52, true, 12), (53, true, 6), (54, true, 2), (55, true, 22), (57, true, 20), (58, true, 20), (60, true, 20), (61, true, 20), (63, true, 40), (65, true, 10), (67, true, 10), (69, true, 20), (71, true, 20), (72, true, 20), (75, true, 40), (76, true, 10), (77, true, 10), (79, true, 20), (80, true, 20), (82, true, 40), (84, true, 10), (85, true, 10), (88, true, 10), (89, true, 5), (90, true, 5), (91, true, 40), (92, true, 10), (94, true, 40), (96, true, 10), (98, true, 10), (100, true, 10), (101, true, 10), (102, true, 20), (103, true, 20), (104, true, 20), (107, true, 20), (108, true, 20), (109, true, 20), (110, false, 10), (111, false, 100), (112, false, 290), (113, true, 20), (114, false, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
