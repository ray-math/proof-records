import ProofLab.Erdos1011N41S9A5L5R509J229T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse1)
    (cert := [(0, true, 5), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 3), (9, true, 5), (10, true, 5), (16, true, 2), (20, true, 5), (21, true, 3), (23, true, 4), (27, true, 1), (28, true, 3), (29, true, 4), (31, true, 2), (32, true, 2), (33, true, 5), (34, true, 5), (36, true, 5), (37, true, 5), (45, true, 2), (46, true, 2), (53, true, 1), (54, true, 3), (61, true, 4), (66, true, 4), (69, true, 4), (72, true, 3), (73, true, 1), (75, true, 4), (76, true, 4), (77, true, 5), (78, true, 3), (80, true, 5), (81, true, 5), (82, true, 2), (83, true, 7), (84, true, 5), (85, true, 4), (87, false, 2), (89, true, 5)])
    (bcert := [(108, false, 4), (110, false, 7), (116, false, 4), (118, false, 7), (356, false, 4), (358, false, 7), (364, false, 3), (366, false, 16), (372, false, 3), (374, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse1)
    (cert := [(0, true, 142), (4, true, 127), (5, true, 127), (8, true, 121), (9, true, 127), (10, true, 142), (11, true, 15), (12, true, 15), (13, true, 15), (14, true, 15), (15, true, 15), (16, true, 248), (17, true, 15), (18, true, 127), (19, true, 375), (20, true, 106), (22, true, 142), (23, true, 37), (24, true, 67), (25, true, 20), (26, true, 40), (27, true, 99), (30, true, 124), (31, true, 124), (33, true, 142), (34, true, 127), (35, true, 15), (36, true, 142), (38, true, 15), (39, true, 15), (40, true, 15), (41, true, 15), (42, true, 15), (43, true, 15), (44, true, 124), (47, true, 15), (48, true, 15), (49, true, 15), (50, true, 15), (51, true, 15), (52, true, 15), (54, true, 6), (55, true, 118), (56, true, 15), (57, true, 15), (58, true, 15), (59, true, 3), (60, true, 121), (62, true, 15), (63, true, 15), (64, true, 13), (65, true, 2), (67, true, 124), (68, true, 27), (70, true, 97), (71, true, 112), (72, true, 3), (73, true, 9), (74, true, 15), (75, true, 124), (76, true, 142), (77, true, 142), (78, true, 142), (79, true, 36), (80, true, 142), (81, true, 142), (82, true, 142), (83, true, 390), (85, true, 127), (86, true, 15), (87, false, 248), (88, true, 502)])
    (bcert := [(108, false, 124), (110, false, 245), (116, false, 124), (118, false, 230), (356, false, 124), (358, false, 230), (364, false, 121), (366, false, 496), (372, false, 106), (374, false, 496)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
