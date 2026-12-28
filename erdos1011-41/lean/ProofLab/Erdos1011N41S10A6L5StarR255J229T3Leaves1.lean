import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (18, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (24, true, 20), (25, true, 5), (26, true, 50), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 20), (36, true, 5), (37, true, 5), (38, true, 6), (39, true, 6), (40, true, 3), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 1), (45, true, 11), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 10), (54, true, 10), (56, true, 20), (57, true, 5), (58, true, 5), (59, true, 10), (61, true, 10), (62, true, 10), (66, true, 15), (67, true, 5), (68, true, 5), (69, true, 5), (70, true, 10), (71, true, 10), (73, true, 20), (74, true, 5), (75, true, 5), (76, true, 10), (79, true, 20), (80, true, 5), (81, true, 20), (85, true, 5), (86, true, 5), (87, true, 5), (89, true, 5), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (96, true, 10), (97, false, 5), (98, false, 50), (99, false, 120), (100, true, 10), (101, true, 10), (102, false, 165)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse1)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (23, true, 10), (24, true, 30), (26, true, 50), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 30), (38, true, 12), (39, true, 12), (40, true, 6), (41, true, 12), (42, true, 12), (43, true, 6), (44, true, 2), (45, true, 22), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 20), (50, true, 10), (51, true, 10), (52, true, 10), (55, true, 10), (56, true, 30), (59, true, 10), (60, true, 10), (63, true, 5), (64, true, 5), (65, true, 30), (70, true, 10), (72, true, 10), (73, true, 30), (77, true, 10), (78, true, 30), (82, true, 15), (83, true, 10), (84, true, 5), (88, true, 10), (90, true, 20), (91, true, 20), (92, true, 20), (93, true, 20), (94, true, 20), (95, true, 10), (98, false, 50), (99, false, 230), (100, true, 20), (101, true, 20), (102, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
