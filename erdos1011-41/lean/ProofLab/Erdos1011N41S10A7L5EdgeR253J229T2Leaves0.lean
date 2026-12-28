import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t2_sparse0)
    (cert := [(1, true, 35), (2, true, 40), (5, true, 40), (6, true, 320), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 40), (21, true, 8), (22, true, 72), (23, true, 40), (24, true, 40), (25, true, 5), (26, true, 40), (28, true, 72), (29, true, 8), (30, true, 80), (31, true, 280), (35, true, 45), (37, true, 8), (38, true, 72), (39, true, 32), (40, true, 72), (41, true, 64), (43, true, 56), (46, true, 80), (49, true, 160), (51, true, 45), (52, true, 30), (53, true, 15), (55, true, 45), (56, true, 35), (57, true, 10), (58, true, 40), (60, true, 5), (62, true, 45), (64, true, 125), (65, true, 5), (66, true, 35), (67, true, 40), (68, true, 40), (69, true, 5), (70, true, 40), (72, true, 40), (73, true, 40), (75, false, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 70), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (23, true, 10), (25, true, 10), (27, true, 2), (29, true, 8), (30, true, 10), (32, true, 10), (33, true, 60), (34, true, 10), (36, true, 10), (39, true, 2), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 12), (45, true, 10), (47, true, 8), (48, true, 12), (50, true, 10), (52, true, 10), (54, true, 10), (57, true, 10), (59, true, 10), (61, true, 10), (63, true, 20), (65, true, 5), (67, true, 70), (68, true, 10), (71, true, 10), (72, true, 10), (75, true, 10), (76, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
