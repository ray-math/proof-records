import ProofLab.Erdos1011N41S10A5L9R479J85T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse1)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (9, true, 4), (10, true, 4), (11, true, 14), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (18, true, 96), (20, true, 18), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 10), (27, true, 4), (29, true, 4), (30, true, 4), (31, true, 18), (34, true, 18), (38, true, 2), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 36), (45, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 9), (54, false, 96)])
    (bcert := [(646, false, 6), (652, false, 10), (772, false, 10), (900, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse1)
    (cert := [(0, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 14), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 2), (19, true, 96), (21, true, 18), (22, true, 4), (23, true, 4), (25, true, 4), (27, true, 4), (28, true, 10), (29, true, 4), (30, true, 4), (32, true, 18), (33, true, 4), (34, true, 4), (35, true, 2), (36, true, 4), (37, true, 4), (39, true, 18), (44, true, 36), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 9), (55, false, 96)])
    (bcert := [(646, false, 10), (652, false, 10), (772, false, 6), (900, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
