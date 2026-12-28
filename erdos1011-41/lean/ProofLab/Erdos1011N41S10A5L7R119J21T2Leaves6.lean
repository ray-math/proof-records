import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse6)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 6), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 6), (7, true, 6), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 24), (12, true, 18), (13, true, 8), (14, true, 18), (15, true, 12), (16, true, 8), (17, true, 8), (18, true, 30), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 8), (26, true, 30), (27, true, 6), (28, true, 2), (29, true, 30), (30, true, 8), (31, true, 8), (32, true, 30), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 30), (37, true, 30), (38, true, 8), (39, true, 30), (40, true, 30), (41, true, 24), (42, true, 6), (43, true, 8), (44, true, 4), (45, true, 20), (46, true, 14), (47, true, 8), (48, true, 24), (49, true, 14), (50, true, 8), (51, true, 7), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 90), (56, true, 30), (57, true, 30), (58, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
