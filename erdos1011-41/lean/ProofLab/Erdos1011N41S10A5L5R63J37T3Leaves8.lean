import ProofLab.Erdos1011N41S10A5L5R63J37T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse8)
    (cert := [(0, true, 22), (1, true, 12), (2, true, 10), (3, true, 20), (4, true, 22), (5, true, 22), (6, true, 6), (7, true, 2), (8, true, 12), (9, true, 2), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 8), (14, true, 22), (16, true, 22), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 8), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 22), (25, true, 22), (27, true, 22), (28, true, 78), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 10), (33, true, 22), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 22), (39, true, 10), (40, true, 6), (41, true, 4), (42, true, 10), (43, true, 10), (44, true, 4), (45, true, 6), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 8), (52, true, 22), (53, true, 14), (54, true, 10), (57, true, 14), (58, true, 8), (59, true, 22), (60, true, 22), (61, true, 22), (63, true, 10), (64, true, 5), (65, true, 17), (66, true, 22), (67, true, 16), (68, true, 44), (70, true, 22), (71, true, 22), (72, true, 22), (73, false, 78), (74, true, 22), (75, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R63J37t3_sparse8)
    (cert := [(5, true, 4), (15, true, 4), (16, true, 18), (24, true, 4), (25, true, 4), (26, true, 18), (29, true, 4), (33, true, 4), (38, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 2), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 2), (59, true, 4), (62, true, 18), (65, true, 9), (68, true, 8), (70, true, 4), (71, true, 4), (72, true, 4), (75, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
