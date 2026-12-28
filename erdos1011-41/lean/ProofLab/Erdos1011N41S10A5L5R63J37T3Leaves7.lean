import ProofLab.Erdos1011N41S10A5L5R63J37T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse7)
    (cert := [(0, true, 11), (1, true, 11), (2, true, 11), (3, true, 11), (4, true, 11), (5, true, 11), (6, true, 11), (8, true, 33), (9, true, 6), (10, true, 2), (11, true, 8), (12, true, 8), (13, true, 5), (14, true, 3), (15, true, 1), (16, true, 1), (17, true, 6), (18, true, 3), (19, true, 5), (20, true, 11), (21, true, 11), (23, true, 69), (24, true, 11), (25, true, 11), (26, true, 11), (28, true, 8), (29, true, 11), (30, true, 8), (31, true, 5), (32, true, 3), (33, true, 8), (34, true, 8), (35, true, 11), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 3), (44, true, 5), (45, true, 11), (46, true, 11), (47, true, 11), (48, true, 11), (50, true, 8), (52, true, 11), (53, true, 11), (54, true, 11), (55, true, 11), (56, true, 11), (57, true, 11), (58, true, 11), (59, true, 11), (60, true, 8), (61, true, 4), (62, true, 18), (63, true, 11), (64, true, 22), (66, true, 11), (67, true, 11), (68, true, 11), (69, false, 69), (71, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse7)
    (cert := [(2, true, 4), (7, true, 4), (8, true, 18), (20, true, 4), (21, true, 4), (22, true, 18), (24, true, 22), (27, true, 18), (29, true, 4), (35, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 2), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 2), (55, true, 4), (56, true, 18), (62, true, 9), (64, true, 8), (66, true, 4), (67, true, 22), (68, true, 4), (70, true, 18), (71, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
