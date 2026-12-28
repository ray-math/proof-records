import ProofLab.Erdos1011N41S10A5L5R253J229T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t3_sparse4)
    (cert := [(0, true, 20), (1, true, 13), (3, true, 20), (4, true, 12), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 7), (11, true, 4), (12, true, 16), (14, true, 20), (17, true, 7), (18, true, 1), (19, true, 6), (20, true, 7), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 7), (31, true, 7), (33, true, 7), (34, true, 12), (35, true, 8), (36, true, 20), (37, true, 4), (38, true, 3), (39, true, 7), (40, true, 7), (43, true, 7), (45, true, 6), (46, true, 1), (49, true, 7), (51, true, 20), (52, true, 4), (53, true, 12), (55, true, 8), (56, true, 24), (58, true, 20), (61, true, 16), (62, true, 20), (64, true, 4), (65, true, 7), (66, true, 5), (67, true, 2), (69, true, 1), (71, true, 6), (73, true, 7), (74, true, 7), (76, true, 5), (78, true, 2), (79, true, 7), (81, true, 7), (84, true, 7), (86, true, 3), (87, true, 4), (88, true, 7), (91, true, 7), (93, true, 7), (95, true, 7), (96, true, 3), (97, true, 7), (98, true, 20), (99, true, 20), (100, true, 13), (101, true, 20), (102, true, 8), (103, true, 20), (104, true, 20), (105, true, 20), (108, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 3 ++ [⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t3_sparse4)
    (cert := [(2, true, 50), (5, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (10, true, 18), (12, true, 50), (13, true, 10), (15, true, 40), (16, true, 18), (18, true, 18), (20, true, 14), (21, true, 4), (22, true, 50), (23, true, 50), (24, true, 50), (25, true, 50), (29, true, 18), (30, true, 6), (32, true, 12), (33, true, 18), (34, true, 50), (36, true, 50), (37, true, 18), (39, true, 18), (41, true, 18), (42, true, 18), (44, true, 8), (47, true, 10), (48, true, 18), (50, true, 50), (54, true, 60), (57, true, 40), (58, true, 30), (59, true, 20), (60, true, 10), (61, true, 60), (62, true, 20), (63, true, 30), (65, true, 18), (66, true, 8), (68, true, 10), (69, true, 6), (70, true, 12), (72, true, 18), (74, true, 14), (75, true, 4), (77, true, 18), (80, true, 18), (81, true, 18), (82, true, 10), (83, true, 8), (85, true, 18), (89, true, 4), (90, true, 14), (92, true, 18), (94, true, 18), (95, true, 18), (96, true, 7), (97, true, 50), (98, true, 50), (99, true, 50), (100, true, 50), (101, true, 50), (102, true, 50), (103, true, 50), (104, true, 50), (105, true, 32), (106, true, 50), (107, true, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
