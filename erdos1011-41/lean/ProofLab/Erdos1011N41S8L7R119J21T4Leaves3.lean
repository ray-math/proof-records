import ProofLab.Erdos1011N41S8L7R119J21T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse3)
    (cert := [(0, true, 42), (1, true, 20), (2, true, 24), (3, true, 22), (4, true, 18), (5, true, 38), (6, true, 36), (7, true, 42), (8, true, 36), (9, true, 14), (10, true, 4), (11, true, 36), (12, true, 36), (13, true, 6), (14, true, 36), (15, true, 4), (16, true, 10), (17, true, 36), (18, true, 14), (19, true, 4), (20, true, 6), (21, true, 4), (22, true, 22), (23, true, 32), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 14), (28, true, 36), (29, true, 6), (30, true, 8), (31, true, 42), (32, true, 6), (33, true, 2), (34, true, 23), (35, true, 42), (36, true, 36), (37, true, 6), (38, true, 36), (39, true, 36), (40, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
