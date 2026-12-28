import ProofLab.Erdos1011N41S10A5L5R253J101T3Sparse67

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t3_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t3_sparse67)
    (cert := [(0, true, 10), (1, true, 6), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 2), (6, true, 3), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 4), (12, true, 3), (13, true, 3), (14, true, 4), (15, true, 3), (16, true, 10), (17, true, 10), (18, true, 3), (19, true, 3), (20, true, 10), (21, true, 4), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 6), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 2), (41, true, 1), (42, true, 10), (43, true, 4), (44, true, 8), (45, true, 10), (46, true, 10), (47, true, 6), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 6), (52, true, 6), (53, true, 10), (54, true, 10), (56, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t3_sparse67_subset r hr


end ProofLab.Erdos1011N41
