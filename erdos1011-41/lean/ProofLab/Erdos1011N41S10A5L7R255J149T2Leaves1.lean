import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse1)
    (cert := [(0, true, 10), (1, true, 4), (3, true, 10), (4, true, 6), (6, true, 6), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 4), (27, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 6), (34, true, 6), (35, true, 2), (36, true, 14), (38, true, 86), (40, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (47, true, 14), (48, true, 10), (50, true, 4), (52, true, 10), (54, true, 4), (55, true, 4), (56, true, 14), (57, true, 10), (60, true, 10), (66, true, 10), (69, true, 10), (70, true, 20), (71, true, 10), (72, true, 10), (73, true, 20), (77, true, 4), (78, true, 4), (79, true, 14), (80, true, 4), (81, true, 8), (82, true, 6), (83, true, 14), (86, true, 4), (87, true, 1), (88, true, 10), (89, true, 10), (90, false, 14), (91, false, 86), (92, false, 10), (93, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse1)
    (cert := [(0, true, 6), (2, true, 2), (3, true, 6), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 6), (8, true, 4), (10, true, 6), (12, true, 6), (13, true, 48), (14, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (22, true, 6), (23, true, 4), (25, true, 5), (26, true, 5), (28, true, 5), (29, true, 5), (33, true, 4), (35, true, 6), (37, true, 5), (38, true, 74), (39, true, 5), (41, true, 5), (42, true, 5), (46, true, 2), (47, true, 8), (49, true, 15), (51, true, 47), (53, true, 10), (56, true, 10), (57, true, 1), (58, true, 1), (59, true, 13), (61, true, 1), (62, true, 1), (63, true, 8), (64, true, 10), (65, true, 5), (66, true, 1), (67, true, 1), (68, true, 13), (69, true, 6), (73, true, 4), (74, true, 1), (75, true, 9), (76, true, 5), (79, true, 10), (81, true, 4), (82, true, 6), (83, true, 4), (84, true, 6), (85, true, 5), (88, true, 6), (89, true, 6), (91, false, 74), (93, false, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
