import ProofLab.Erdos1011N41S10A5L5R255J229T5Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse4)
    (cert := [(15, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (61, true, 1), (62, true, 1), (67, true, 1), (70, false, 1), (72, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t5_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 5 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t5_sparse4)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 6), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 2), (13, true, 4), (14, true, 6), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 6), (22, true, 6), (23, true, 6), (24, true, 10), (25, true, 20), (26, true, 10), (27, true, 10), (28, true, 6), (29, true, 6), (30, true, 4), (31, true, 2), (32, true, 6), (33, true, 6), (34, true, 12), (35, true, 12), (36, true, 6), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 20), (41, true, 12), (42, true, 12), (43, true, 6), (44, true, 2), (45, true, 22), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 4), (52, true, 2), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 4), (57, true, 2), (58, true, 3), (59, true, 7), (60, true, 20), (63, true, 20), (64, true, 14), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 20), (71, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
