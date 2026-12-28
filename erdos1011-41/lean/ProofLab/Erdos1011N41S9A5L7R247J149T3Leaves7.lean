import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse7)
    (cert := [(1, true, 30), (2, true, 35), (3, true, 25), (4, true, 390), (6, true, 5), (7, true, 44), (8, true, 210), (9, true, 9), (10, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 9), (19, true, 5), (20, true, 10), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 30), (25, true, 5), (32, true, 30), (33, true, 5), (34, true, 5), (36, true, 286), (38, true, 5), (39, true, 44), (40, true, 44), (41, true, 332), (42, true, 623), (43, true, 9), (44, true, 588), (47, true, 21), (48, true, 408), (49, true, 9), (52, true, 5), (57, true, 39), (58, true, 39), (59, true, 39), (60, true, 39), (61, true, 44), (62, true, 44), (63, true, 44), (64, true, 44), (65, true, 44), (66, true, 44), (67, true, 5), (68, true, 5), (69, true, 5), (71, true, 9), (72, true, 9), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 6), (79, true, 210), (81, true, 30), (82, true, 9), (83, true, 5), (84, true, 413), (85, true, 15), (86, false, 1227)])
    (bcert := [(110, false, 210), (140, false, 166), (358, false, 180), (366, false, 630), (388, false, 180), (396, false, 344)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 6), (5, true, 1), (7, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (24, true, 1), (26, true, 1), (27, true, 1), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 1), (35, true, 1), (36, true, 2), (37, true, 1), (40, true, 2), (42, true, 1), (45, true, 2), (46, true, 1), (47, true, 2), (50, true, 43), (51, true, 8), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 8), (56, true, 8), (66, true, 16), (68, true, 1), (70, true, 1), (77, true, 1), (78, true, 1), (80, true, 3), (81, true, 2), (87, false, 43)])
    (bcert := [(172, false, 1), (366, false, 7), (396, false, 5), (428, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
