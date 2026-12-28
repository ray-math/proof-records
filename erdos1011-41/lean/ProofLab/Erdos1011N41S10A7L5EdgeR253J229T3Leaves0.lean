import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse0)
    (cert := [(1, true, 70), (2, true, 80), (3, true, 80), (4, true, 640), (5, true, 80), (6, true, 80), (7, true, 80), (8, true, 80), (9, true, 80), (10, true, 80), (11, true, 80), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 80), (16, true, 80), (17, true, 80), (18, true, 16), (19, true, 144), (20, true, 80), (21, true, 80), (22, true, 10), (23, true, 80), (24, true, 144), (25, true, 16), (27, true, 160), (28, true, 560), (31, true, 90), (33, true, 16), (34, true, 144), (35, true, 64), (36, true, 144), (37, true, 128), (38, true, 112), (40, true, 160), (43, true, 320), (45, true, 90), (46, true, 60), (47, true, 30), (49, true, 90), (50, true, 70), (51, true, 20), (52, true, 80), (53, true, 10), (55, true, 90), (58, true, 250), (59, true, 45), (60, true, 35), (61, true, 80), (62, true, 80), (63, true, 10), (64, true, 80), (65, true, 80), (66, true, 80), (68, false, 560)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse0)
    (cert := [(0, true, 30), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (19, true, 40), (21, true, 40), (23, true, 10), (24, true, 8), (25, true, 32), (26, true, 40), (29, true, 40), (30, true, 10), (32, true, 8), (34, true, 32), (35, true, 8), (36, true, 48), (37, true, 8), (38, true, 16), (39, true, 16), (40, true, 40), (41, true, 40), (42, true, 40), (44, true, 10), (46, true, 10), (48, true, 10), (51, true, 10), (52, true, 10), (54, true, 10), (56, true, 40), (57, true, 10), (59, true, 5), (60, true, 15), (61, true, 10), (62, true, 40), (64, true, 40), (65, true, 40), (66, true, 40), (68, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
