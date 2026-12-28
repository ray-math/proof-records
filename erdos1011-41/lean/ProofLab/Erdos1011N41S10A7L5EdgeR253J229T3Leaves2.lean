import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse2)
    (cert := [(0, true, 80), (2, true, 80), (3, true, 80), (4, true, 30), (5, true, 64), (6, true, 384), (7, true, 80), (8, true, 16), (9, true, 80), (10, true, 16), (11, true, 80), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 80), (16, true, 80), (17, true, 80), (18, true, 80), (19, true, 80), (20, true, 80), (21, true, 16), (22, true, 16), (23, true, 80), (24, true, 66), (26, true, 80), (27, true, 16), (28, true, 96), (29, true, 304), (31, true, 64), (33, true, 66), (34, true, 80), (35, true, 16), (37, true, 64), (39, true, 64), (40, true, 64), (42, true, 96), (45, true, 192), (47, true, 66), (49, true, 66), (51, true, 66), (52, true, 14), (53, true, 52), (54, true, 50), (55, true, 16), (57, true, 66), (58, true, 28), (59, true, 14), (60, true, 120), (61, true, 33), (62, true, 15), (63, true, 80), (64, true, 80), (65, true, 50), (66, true, 80), (67, true, 80), (69, true, 64), (70, false, 304)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 3 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse2)
    (cert := [(0, true, 40), (1, true, 30), (2, true, 40), (3, true, 40), (4, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (20, true, 40), (22, true, 40), (24, true, 10), (25, true, 8), (27, true, 32), (28, true, 40), (30, true, 40), (32, true, 10), (34, true, 40), (36, true, 8), (37, true, 16), (38, true, 8), (39, true, 16), (40, true, 48), (41, true, 40), (43, true, 32), (44, true, 48), (46, true, 10), (48, true, 10), (50, true, 10), (52, true, 10), (55, true, 10), (56, true, 10), (58, true, 30), (59, true, 20), (61, true, 5), (62, true, 15), (63, true, 40), (64, true, 10), (66, true, 40), (67, true, 40), (70, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
