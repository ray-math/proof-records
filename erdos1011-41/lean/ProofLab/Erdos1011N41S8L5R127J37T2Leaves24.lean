import ProofLab.Erdos1011N41S8L5R127J37T2Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse24)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 7), (3, true, 18), (4, true, 11), (5, true, 18), (6, true, 7), (7, true, 18), (8, true, 11), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 11), (14, true, 18), (15, true, 11), (16, true, 4), (17, true, 11), (18, true, 1), (19, true, 3), (20, true, 18), (21, true, 11), (22, true, 1), (23, true, 3), (24, true, 4), (25, true, 1), (26, true, 3), (27, true, 4), (28, true, 4), (29, true, 11), (30, true, 2), (31, true, 7), (32, true, 18), (33, true, 18), (34, true, 11), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
