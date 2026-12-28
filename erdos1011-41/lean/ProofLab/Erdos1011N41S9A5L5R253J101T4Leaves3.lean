import ProofLab.Erdos1011N41S9A5L5R253J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse3)
    (cert := [(0, true, 10), (1, true, 3), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 2), (21, true, 10), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (27, true, 8), (28, true, 10), (29, true, 1), (30, true, 4), (31, true, 5), (32, true, 10), (33, true, 10), (34, true, 5), (35, true, 5), (36, true, 30), (37, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
