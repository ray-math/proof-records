import ProofLab.Erdos1011N41S10A5L7R191J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse0)
    (cert := [(0, true, 108), (2, true, 18), (3, true, 108), (5, true, 108), (6, true, 90), (7, true, 18), (9, true, 90), (10, true, 90), (11, true, 108), (12, true, 108), (13, true, 108), (14, true, 108), (15, true, 108), (16, true, 18), (17, true, 16), (18, true, 14), (19, true, 96), (20, true, 126), (22, true, 108), (23, true, 18), (24, true, 486), (27, true, 126), (30, true, 126), (31, true, 126), (33, true, 54), (34, true, 72), (35, true, 126), (38, true, 126), (40, true, 126), (42, true, 108), (43, true, 18), (46, true, 142), (47, true, 46), (48, true, 16), (49, true, 48), (51, true, 142), (52, true, 16), (53, true, 94), (54, true, 34), (55, true, 142), (56, true, 2), (57, true, 16), (59, true, 72), (60, true, 54), (61, true, 126), (63, true, 126), (67, true, 18), (68, true, 108), (69, true, 18), (71, true, 108), (72, true, 108), (73, true, 18), (76, true, 63), (78, true, 108), (79, true, 108), (85, false, 126), (86, false, 486)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 3 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t3_sparse0)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (8, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 6), (21, true, 6), (22, true, 3), (23, true, 3), (25, true, 3), (26, true, 39), (27, true, 4), (28, true, 2), (29, true, 6), (32, true, 6), (33, true, 6), (36, true, 5), (37, true, 1), (39, true, 6), (41, true, 6), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 1), (47, true, 1), (48, true, 7), (50, true, 7), (51, true, 4), (52, true, 1), (54, true, 4), (55, true, 7), (58, true, 3), (60, true, 6), (62, true, 6), (64, true, 3), (65, true, 3), (66, true, 6), (70, true, 6), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (79, true, 3), (85, false, 6), (86, true, 3), (87, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
