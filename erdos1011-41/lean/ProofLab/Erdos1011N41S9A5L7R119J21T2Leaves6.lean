import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse6)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (3, true, 2), (4, true, 4), (5, true, 2), (6, true, 4), (8, true, 2), (9, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 4), (16, true, 6), (17, true, 4), (18, true, 4), (19, true, 8), (20, true, 58), (23, true, 10), (25, true, 10), (27, true, 4), (29, true, 6), (30, true, 4), (31, true, 2), (32, true, 4), (33, true, 10), (36, true, 2), (37, true, 4), (38, true, 4), (39, true, 20), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 4), (45, true, 2), (46, true, 4), (47, true, 5), (48, true, 4), (49, true, 4), (50, false, 4), (51, true, 12), (54, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 2), (21, true, 1), (22, true, 11), (24, true, 2), (26, true, 2), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (34, true, 1), (35, true, 1), (37, true, 2), (40, true, 4), (41, true, 1), (42, true, 1), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, false, 1), (51, true, 3), (54, true, 1), (55, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
