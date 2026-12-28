import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse22)
    (cert := [(0, true, 2), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 1), (16, true, 2), (17, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 6), (30, true, 2), (31, true, 1), (33, true, 1), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (47, true, 2), (49, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 2), (58, true, 1), (60, true, 2), (62, true, 2), (63, true, 2), (66, true, 6), (67, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse22)
    (cert := [(0, true, 16), (1, true, 10), (2, true, 2), (3, true, 14), (4, true, 14), (5, true, 2), (6, true, 2), (7, true, 6), (8, true, 10), (9, true, 16), (10, true, 10), (11, true, 16), (12, true, 20), (13, true, 10), (14, true, 16), (15, true, 6), (16, true, 16), (17, true, 14), (18, true, 4), (19, true, 8), (21, true, 8), (22, true, 6), (23, true, 8), (24, true, 20), (25, true, 20), (26, true, 4), (27, true, 20), (29, true, 16), (30, true, 6), (32, true, 8), (33, true, 8), (34, true, 20), (35, true, 4), (36, true, 8), (37, true, 8), (38, true, 16), (39, true, 8), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 6), (46, true, 6), (48, true, 6), (50, true, 10), (51, true, 4), (52, true, 8), (53, true, 8), (54, true, 8), (56, true, 20), (57, true, 4), (58, true, 3), (59, true, 5), (60, true, 16), (61, true, 10), (62, true, 16), (63, true, 16), (66, true, 64), (67, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse22_subset r hr


end ProofLab.Erdos1011N41
