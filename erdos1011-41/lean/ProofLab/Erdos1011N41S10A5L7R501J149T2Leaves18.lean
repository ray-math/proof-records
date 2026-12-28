import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse18)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (3, true, 1), (4, true, 2), (7, true, 4), (8, true, 1), (10, true, 2), (11, true, 4), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 12), (29, true, 4), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 4), (39, true, 2), (41, true, 2), (42, true, 2), (43, true, 4), (45, true, 4), (47, true, 4), (49, true, 4), (51, true, 4), (53, true, 4), (54, true, 4), (55, true, 8), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 4), (67, true, 2), (68, true, 4), (69, true, 4), (72, true, 8), (73, true, 4), (74, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(757, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(757, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse18)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (21, true, 2), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 5), (28, true, 2), (30, true, 2), (32, true, 1), (34, true, 1), (35, true, 2), (36, true, 1), (38, true, 1), (40, true, 1), (43, true, 1), (44, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (50, true, 3), (52, true, 2), (54, true, 2), (56, true, 3), (57, true, 1), (58, true, 1), (60, true, 1), (61, true, 2), (63, true, 1), (64, true, 1), (65, true, 5), (66, true, 3), (67, true, 2), (68, true, 3), (72, true, 4), (73, true, 5), (74, true, 2), (75, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
