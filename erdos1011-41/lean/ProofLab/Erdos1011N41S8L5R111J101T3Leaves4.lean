import ProofLab.Erdos1011N41S8L5R111J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse4)
    (cert := [(0, true, 36), (1, true, 4), (2, true, 26), (3, true, 26), (4, true, 10), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 4), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 10), (16, true, 22), (17, true, 4), (18, true, 10), (19, true, 6), (20, true, 36), (21, true, 10), (22, true, 6), (23, true, 4), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 26), (29, true, 10), (30, true, 10), (31, true, 8), (32, true, 2), (33, true, 26), (34, true, 13), (35, true, 36), (36, true, 36), (37, true, 36), (38, true, 36), (39, true, 36), (40, true, 26), (41, true, 10), (43, true, 52), (44, true, 26), (46, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
