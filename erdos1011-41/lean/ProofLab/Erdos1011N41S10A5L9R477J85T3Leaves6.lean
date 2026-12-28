import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 8), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 1), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 1), (43, true, 1), (44, true, 2), (45, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 2), (54, true, 2), (55, true, 2), (56, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse6)
    (cert := [(15, true, 2), (40, true, 10), (42, true, 2), (43, true, 2), (45, true, 4), (46, true, 2), (47, true, 1), (58, false, 2), (59, false, 10)])
    (bcert := [(142, false, 2), (262, false, 2), (622, false, 2), (652, false, 2), (654, false, 4), (697, false, 2), (742, false, 2), (772, false, 2), (774, false, 4), (782, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
