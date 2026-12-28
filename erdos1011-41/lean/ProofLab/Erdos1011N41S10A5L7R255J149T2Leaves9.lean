import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse9)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 1), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 9), (10, true, 20), (11, true, 10), (12, true, 9), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (30, true, 1), (31, true, 7), (33, true, 4), (34, true, 10), (35, true, 70), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 11), (41, true, 10), (43, true, 1), (45, true, 10), (46, true, 1), (47, true, 1), (48, true, 11), (49, true, 10), (50, true, 10), (52, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 1), (65, true, 1), (66, true, 11), (68, true, 1), (70, true, 4), (71, true, 7), (72, true, 11), (73, true, 1), (74, true, 4), (76, true, 10), (77, true, 10), (78, true, 10), (79, false, 70), (80, false, 10), (82, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse9)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 10), (5, true, 8), (6, true, 8), (8, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (32, true, 8), (33, true, 4), (34, true, 10), (35, true, 70), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 12), (42, true, 10), (43, true, 2), (44, true, 10), (46, true, 2), (47, true, 2), (48, true, 12), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 10), (54, true, 20), (55, true, 10), (56, true, 10), (57, true, 20), (63, true, 2), (65, true, 2), (66, true, 12), (67, true, 2), (69, true, 4), (71, true, 8), (72, true, 12), (73, true, 2), (74, true, 3), (75, true, 10), (77, true, 10), (78, true, 10), (79, false, 70), (80, false, 10), (81, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse9_subset r hr


end ProofLab.Erdos1011N41
