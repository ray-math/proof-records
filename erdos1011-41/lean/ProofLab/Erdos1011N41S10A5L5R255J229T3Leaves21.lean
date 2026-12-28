import ProofLab.Erdos1011N41S10A5L5R255J229T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse21)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 6), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 6), (16, true, 6), (18, true, 10), (19, true, 60), (20, true, 60), (21, true, 50), (25, true, 6), (27, true, 6), (28, true, 6), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 6), (34, true, 6), (37, true, 4), (38, true, 2), (39, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 3), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 1), (53, true, 11), (54, true, 6), (57, true, 6), (59, true, 2), (61, true, 4), (62, true, 6), (65, true, 6), (66, true, 2), (68, true, 4), (69, true, 6), (71, true, 6), (72, true, 6), (74, true, 4), (75, true, 2), (76, true, 1), (77, true, 4), (78, true, 10), (82, true, 60), (83, true, 60), (84, true, 10), (85, true, 10), (86, true, 54), (87, true, 10), (88, true, 130), (90, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse21)
    (cert := [(0, true, 410), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 410), (10, true, 50), (11, true, 45), (12, true, 45), (13, true, 45), (15, true, 50), (17, true, 50), (18, true, 500), (22, true, 500), (23, true, 450), (24, true, 500), (26, true, 50), (27, true, 50), (29, true, 50), (30, true, 45), (31, true, 45), (32, true, 45), (33, true, 50), (34, true, 40), (35, true, 10), (36, true, 10), (38, true, 40), (39, true, 20), (40, true, 30), (41, true, 50), (42, true, 54), (43, true, 54), (44, true, 27), (45, true, 45), (46, true, 45), (47, true, 45), (48, true, 90), (49, true, 54), (50, true, 54), (51, true, 27), (52, true, 9), (53, true, 99), (55, true, 50), (56, true, 10), (58, true, 40), (60, true, 50), (63, true, 50), (64, true, 50), (67, true, 50), (70, true, 50), (71, true, 50), (73, true, 50), (74, true, 50), (76, true, 5), (77, true, 40), (78, true, 500), (79, true, 410), (80, true, 410), (81, true, 410), (82, true, 500), (83, true, 500), (84, true, 500), (85, true, 500), (86, true, 450), (87, true, 90), (88, true, 500), (90, true, 1450)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse21_subset r hr


end ProofLab.Erdos1011N41
