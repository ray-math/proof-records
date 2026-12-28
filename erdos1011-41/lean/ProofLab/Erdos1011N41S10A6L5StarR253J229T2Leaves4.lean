import ProofLab.Erdos1011N41S10A6L5StarR253J229T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (15, true, 10), (17, true, 2), (18, true, 6), (19, true, 2), (20, true, 10), (22, true, 10), (23, true, 10), (25, true, 10), (26, true, 60), (29, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (37, true, 6), (38, true, 2), (39, true, 10), (40, true, 2), (42, true, 10), (43, true, 2), (46, true, 10), (47, true, 12), (49, true, 10), (52, true, 10), (55, true, 10), (56, true, 10), (58, true, 10), (60, true, 10), (62, true, 5), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (73, true, 20), (74, true, 10), (75, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 5), (14, true, 10), (16, true, 10), (17, true, 4), (18, true, 6), (20, true, 5), (21, true, 5), (22, true, 10), (24, true, 10), (25, true, 10), (27, true, 10), (28, true, 60), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 2), (34, true, 8), (35, true, 2), (36, true, 12), (37, true, 6), (39, true, 4), (41, true, 10), (44, true, 6), (45, true, 2), (48, true, 12), (50, true, 10), (51, true, 5), (53, true, 5), (54, true, 10), (57, true, 10), (59, true, 10), (61, true, 10), (62, true, 5), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (73, true, 20), (74, true, 10), (75, true, 10), (76, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
