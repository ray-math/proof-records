import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse4)
    (cert := [(1, true, 14), (2, true, 14), (3, true, 14), (4, true, 11), (7, true, 9), (8, true, 14), (9, true, 14), (10, true, 8), (12, true, 14), (17, true, 5), (19, true, 14), (23, true, 14), (25, true, 14), (26, true, 12), (27, true, 12), (28, true, 10), (30, true, 5), (31, true, 12), (32, true, 8), (33, true, 2), (34, true, 6), (35, true, 2), (36, true, 2), (37, true, 4), (38, true, 6), (39, true, 12), (40, true, 8), (41, true, 2), (42, true, 10), (43, true, 6), (44, true, 4), (46, true, 5), (48, true, 5), (50, true, 5), (55, true, 9), (56, true, 6), (57, true, 4), (58, true, 3), (61, true, 3), (63, true, 3), (64, true, 2), (66, true, 2), (67, true, 14), (68, true, 3), (69, true, 14), (71, true, 14), (72, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse4)
    (cert := [(0, true, 4), (5, true, 4), (6, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 14), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 2), (20, true, 4), (21, true, 4), (22, true, 9), (24, true, 91), (26, true, 4), (27, true, 4), (29, true, 18), (31, true, 4), (39, true, 4), (45, true, 18), (47, true, 18), (49, true, 4), (50, true, 4), (51, true, 2), (52, true, 4), (53, true, 4), (54, true, 36), (58, true, 4), (59, true, 5), (60, true, 4), (62, true, 5), (65, true, 9), (68, true, 4), (70, true, 8), (71, false, 9), (72, false, 91)])
    (bcert := [(358, false, 5), (364, false, 5), (388, false, 5), (420, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
