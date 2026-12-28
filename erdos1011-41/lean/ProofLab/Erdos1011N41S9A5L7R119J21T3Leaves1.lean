import ProofLab.Erdos1011N41S9A5L7R119J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse1)
    (cert := [(7, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (41, false, 1), (43, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 3 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t3_sparse1)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 70), (8, true, 8), (9, true, 14), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 76), (14, true, 64), (17, true, 2), (18, true, 6), (19, true, 6), (20, true, 2), (21, true, 12), (22, true, 6), (23, true, 4), (24, true, 4), (25, true, 6), (26, true, 6), (27, true, 2), (28, true, 14), (29, true, 14), (30, true, 28), (31, true, 2), (32, true, 6), (33, true, 6), (34, true, 2), (35, true, 6), (36, true, 6), (37, true, 7), (38, true, 6), (39, true, 6), (40, false, 6), (41, false, 64), (42, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
