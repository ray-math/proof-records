import ProofLab.Erdos1011N41S10A5L5R255J229T3Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse18)
    (cert := [(14, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (60, true, 1), (61, true, 1), (66, true, 1), (68, false, 1), (72, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(557, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t3_sparse18)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 6), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 6), (13, true, 6), (14, true, 50), (15, true, 10), (16, true, 60), (17, true, 60), (18, true, 6), (21, true, 6), (22, true, 6), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 6), (27, true, 6), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 6), (35, true, 6), (36, true, 3), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 1), (45, true, 11), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 2), (50, true, 4), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 2), (57, true, 4), (58, true, 1), (59, true, 4), (60, true, 60), (61, true, 50), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 4), (66, true, 60), (67, true, 10), (68, false, 50), (71, true, 130)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse18_subset r hr


end ProofLab.Erdos1011N41
