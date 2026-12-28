import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 20), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 5), (11, true, 6), (13, true, 10), (14, true, 10), (15, true, 10), (18, true, 10), (20, true, 4), (21, true, 5), (22, true, 5), (24, true, 4), (25, true, 5), (26, true, 5), (28, true, 4), (29, true, 4), (32, true, 2), (33, true, 2), (34, true, 6), (35, true, 4), (36, true, 4), (37, true, 105), (38, true, 5), (40, true, 5), (41, true, 4), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 10), (46, true, 5), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 14), (51, true, 15), (53, true, 4), (55, true, 15), (56, true, 5), (57, true, 5), (58, true, 4), (60, true, 4), (61, true, 14), (62, true, 10), (63, true, 5), (64, true, 15), (65, true, 10), (66, true, 5), (67, true, 5), (68, true, 10), (74, true, 10), (75, true, 5), (76, true, 4), (78, true, 4), (79, true, 14), (80, true, 4), (82, true, 14), (83, true, 2), (84, true, 10), (86, true, 2), (87, true, 4), (88, true, 1), (91, true, 5), (93, true, 10), (94, true, 10), (95, false, 105), (97, false, 25), (98, false, 10), (99, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse5)
    (cert := [(0, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 2), (23, true, 2), (27, true, 2), (30, true, 2), (31, true, 2), (34, true, 6), (35, true, 6), (37, true, 70), (39, true, 10), (41, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 12), (52, true, 10), (53, true, 2), (54, true, 10), (58, true, 2), (59, true, 2), (61, true, 12), (62, true, 10), (64, true, 10), (67, true, 10), (69, true, 10), (70, true, 20), (71, true, 10), (72, true, 10), (73, true, 20), (76, true, 2), (77, true, 2), (79, true, 12), (81, true, 2), (82, true, 12), (85, true, 6), (86, true, 6), (89, true, 2), (90, true, 3), (91, true, 8), (92, true, 10), (94, true, 10), (95, false, 70), (96, true, 10), (97, false, 10), (98, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
