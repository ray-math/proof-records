import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse19)
    (cert := [(32, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (49, true, 1), (66, true, 1), (67, false, 1), (68, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse19)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 20), (16, true, 24), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 12), (22, true, 8), (23, true, 18), (24, true, 9), (25, true, 6), (26, true, 21), (27, true, 6), (28, true, 20), (29, true, 15), (30, true, 12), (31, true, 6), (33, true, 24), (34, true, 24), (35, true, 24), (36, true, 21), (37, true, 12), (43, true, 6), (44, true, 21), (45, true, 6), (46, true, 24), (47, true, 15), (48, true, 15), (50, true, 3), (51, true, 4), (52, true, 16), (53, true, 20), (54, true, 4), (55, true, 12), (56, true, 4), (57, true, 3), (58, true, 5), (59, true, 4), (60, true, 24), (61, true, 24), (62, true, 24), (64, false, 6), (65, false, 3), (66, true, 48), (67, true, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse19_subset r hr


end ProofLab.Erdos1011N41
