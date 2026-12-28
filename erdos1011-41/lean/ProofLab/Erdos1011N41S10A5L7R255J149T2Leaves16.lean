import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse16)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 19), (5, true, 1), (7, true, 7), (8, true, 4), (9, true, 7), (10, true, 8), (11, true, 8), (13, true, 19), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 8), (21, true, 8), (22, true, 4), (24, true, 4), (25, true, 15), (26, true, 4), (27, true, 15), (28, true, 8), (29, true, 8), (30, true, 15), (31, true, 4), (33, true, 8), (34, true, 12), (36, true, 9), (37, true, 3), (38, true, 2), (39, true, 6), (40, true, 8), (43, true, 12), (44, true, 1), (46, true, 7), (47, true, 8), (48, true, 11), (49, true, 4), (50, true, 4), (51, true, 4), (57, true, 4), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 4), (64, true, 8), (65, true, 8), (66, true, 8), (68, false, 8), (69, false, 15), (70, false, 8), (71, true, 15), (72, true, 15), (73, true, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse16)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 13), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 10), (21, true, 10), (22, true, 2), (23, true, 23), (24, true, 2), (26, true, 2), (31, true, 2), (32, true, 13), (33, true, 10), (34, true, 5), (35, true, 7), (36, true, 8), (37, true, 4), (38, true, 4), (40, true, 10), (41, true, 4), (42, true, 8), (45, true, 4), (47, true, 4), (49, true, 11), (51, true, 1), (52, true, 3), (53, true, 10), (54, true, 8), (55, true, 24), (56, true, 8), (58, true, 2), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 2), (63, true, 3), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 23), (68, false, 7), (69, false, 2), (70, true, 46), (73, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse16_subset r hr


end ProofLab.Erdos1011N41
