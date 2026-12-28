import ProofLab.Erdos1011N41S10A5L7R511J405T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse12)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (24, true, 5), (25, true, 4), (26, true, 1), (27, true, 1), (28, true, 4), (29, true, 1), (30, true, 6), (31, true, 10), (32, true, 6), (33, true, 4), (34, true, 7), (35, true, 3), (36, true, 3), (37, true, 7), (38, true, 6), (41, true, 10), (44, true, 10), (45, true, 10), (48, true, 10), (50, true, 10), (51, true, 5), (52, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (64, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse12)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 4), (23, true, 1), (24, true, 10), (27, true, 1), (28, true, 4), (29, true, 6), (30, true, 1), (31, true, 10), (32, true, 10), (34, true, 10), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 4), (40, true, 3), (42, true, 10), (43, true, 10), (46, true, 10), (47, true, 10), (49, true, 10), (51, true, 5), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (63, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
