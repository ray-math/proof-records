import ProofLab.Erdos1011N41S10A5L7R191J149T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse5)
    (cert := [(0, true, 198), (1, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 198), (9, true, 198), (10, true, 108), (11, true, 90), (12, true, 198), (13, true, 132), (14, true, 66), (15, true, 22), (16, true, 22), (17, true, 154), (18, true, 72), (19, true, 36), (25, true, 198), (26, true, 198), (28, true, 18), (29, true, 90), (30, true, 154), (31, true, 44), (32, true, 198), (33, true, 18), (35, true, 90), (36, true, 108), (37, true, 198), (38, true, 198), (39, true, 18), (40, true, 90), (41, true, 90), (42, true, 108), (43, true, 220), (44, true, 88), (45, true, 66), (46, true, 22), (47, true, 220), (48, true, 176), (49, true, 22), (50, true, 220), (52, true, 36), (53, true, 72), (55, true, 108), (56, true, 108), (59, true, 108), (60, true, 108), (63, true, 108), (64, true, 54), (65, true, 45), (66, true, 198), (67, true, 198), (68, true, 198), (70, true, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse5)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 14), (10, true, 2), (12, true, 2), (14, true, 2), (17, true, 2), (20, true, 2), (21, true, 2), (22, true, 12), (23, true, 8), (24, true, 14), (27, true, 12), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (61, true, 2), (62, true, 2), (64, true, 1), (66, true, 2), (67, true, 12), (68, true, 2), (69, true, 36), (70, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
