import ProofLab.Erdos1011N41S10A5L5R125J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse4)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 5), (3, true, 20), (4, true, 5), (5, true, 20), (6, true, 15), (7, true, 15), (8, true, 20), (9, true, 20), (10, true, 5), (11, true, 5), (12, true, 15), (13, true, 5), (14, true, 40), (15, true, 2), (16, true, 2), (17, true, 20), (18, true, 20), (19, true, 20), (21, true, 2), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 45), (27, true, 265), (30, true, 2), (31, true, 2), (33, true, 60), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 60), (40, true, 2), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 2), (45, true, 20), (47, true, 14), (48, true, 10), (49, true, 18), (50, true, 2), (51, true, 18), (52, true, 44), (54, true, 60), (55, true, 20), (56, true, 40), (58, true, 60), (59, true, 2), (61, true, 20), (62, true, 20), (63, true, 18), (64, true, 4), (65, true, 1), (66, true, 29), (67, true, 15), (68, true, 20), (69, true, 20), (70, true, 40), (71, true, 40), (72, false, 45), (73, false, 265)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 2 ++ [⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t2_sparse4)
    (cert := [(0, true, 20), (1, true, 30), (2, true, 10), (3, true, 30), (4, true, 10), (5, true, 30), (6, true, 20), (7, true, 20), (8, true, 30), (9, true, 30), (10, true, 10), (11, true, 10), (12, true, 20), (15, true, 16), (16, true, 16), (19, true, 30), (20, true, 10), (21, true, 6), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 30), (26, true, 70), (28, true, 30), (29, true, 16), (31, true, 16), (32, true, 30), (34, true, 10), (35, true, 6), (36, true, 16), (37, true, 16), (38, true, 30), (40, true, 16), (43, true, 30), (44, true, 16), (45, true, 14), (46, true, 18), (49, true, 14), (50, true, 16), (51, true, 14), (52, true, 32), (53, true, 30), (55, true, 30), (57, true, 30), (59, true, 8), (60, true, 8), (61, true, 2), (62, true, 30), (63, true, 14), (65, true, 8), (66, true, 7), (67, true, 20), (68, true, 30), (69, true, 30), (70, true, 60), (71, true, 60), (72, false, 70), (73, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
