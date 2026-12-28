import ProofLab.Erdos1011N41S10A5L5R253J229T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse4)
    (cert := [(14, true, 10), (15, true, 4), (16, true, 4), (17, true, 2), (18, true, 10), (21, true, 10), (23, true, 20), (24, true, 30), (28, true, 2), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 24), (34, true, 10), (36, true, 20), (38, true, 5), (46, true, 20), (47, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse4)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 1), (27, true, 16), (30, true, 2), (33, true, 4), (35, true, 2), (37, true, 4), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (48, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
