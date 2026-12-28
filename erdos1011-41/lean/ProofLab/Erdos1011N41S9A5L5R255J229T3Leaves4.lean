import ProofLab.Erdos1011N41S9A5L5R255J229T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t3_sparse4)
    (cert := [(0, true, 14810), (1, true, 12770), (2, true, 12740), (3, true, 912), (4, true, 912), (5, true, 240), (6, true, 1800), (7, true, 240), (8, true, 1800), (9, true, 240), (10, true, 170), (11, true, 1630), (12, true, 240), (13, true, 1800), (14, true, 240), (15, true, 1800), (16, true, 12770), (17, true, 12770), (18, true, 240), (19, true, 1800), (20, true, 12344), (21, true, 30), (22, true, 240), (23, true, 1800), (24, true, 30), (25, true, 12986), (26, true, 12770), (27, true, 2040), (28, true, 13658), (29, true, 24), (30, true, 13226), (31, true, 12098), (32, true, 1584), (33, true, 1800), (34, true, 2040), (35, true, 2040), (36, true, 2040), (37, true, 1800), (38, true, 1800), (39, true, 30), (40, true, 2010), (41, true, 2040), (42, true, 2040), (43, true, 1800), (44, true, 1800), (45, true, 12344), (46, true, 2040), (47, true, 2070), (48, true, 2040), (49, true, 1800), (50, true, 30), (51, true, 1800), (52, true, 2040), (53, true, 410), (54, true, 1630), (55, true, 2040), (56, true, 1800), (57, true, 1800), (58, true, 396), (59, true, 11948), (60, true, 1820), (61, true, 220), (62, true, 2070), (63, true, 2040), (64, true, 1800), (65, true, 30), (66, true, 1630), (67, true, 170), (68, true, 12344), (69, true, 2040), (70, true, 2070), (71, true, 2040), (72, true, 1800), (73, true, 30), (74, true, 426), (75, true, 396), (76, true, 10730), (77, true, 792), (78, true, 1830), (79, true, 12344), (80, true, 2070), (81, true, 30), (82, true, 30), (83, true, 426), (84, true, 5929), (85, true, 2466), (86, true, 14810), (87, true, 14810), (88, true, 14810), (89, true, 14810), (90, true, 14810), (91, true, 14810), (92, true, 14810), (93, true, 14810), (94, true, 12770), (95, true, 1800), (96, true, 240), (97, true, 25540)])
    (bcert := [(102, false, 456), (108, false, 456), (116, false, 456), (358, false, 240), (364, false, 456)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
