import ProofLab.Erdos1011N41S8L5R125J101T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 4 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t4_sparse5)
    (cert := [(0, true, 36), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 10), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 4), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 10), (15, true, 4), (16, true, 26), (17, true, 10), (18, true, 32), (19, true, 10), (20, true, 26), (21, true, 10), (22, true, 6), (23, true, 4), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 26), (29, true, 10), (30, true, 10), (31, true, 8), (32, true, 2), (33, true, 13), (34, true, 36), (35, true, 36), (36, true, 36), (37, true, 36), (38, true, 36), (39, true, 26), (40, true, 10), (42, true, 26), (43, true, 52), (44, true, 26), (45, true, 26)])
    (bcert := [(238, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t4_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
