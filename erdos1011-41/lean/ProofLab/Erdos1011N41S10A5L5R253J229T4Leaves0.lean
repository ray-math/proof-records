import ProofLab.Erdos1011N41S10A5L5R253J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t4_sparse0)
    (cert := [(0, true, 70), (1, true, 190), (2, true, 190), (3, true, 190), (4, true, 190), (5, true, 190), (6, true, 100), (7, true, 190), (8, true, 190), (9, true, 100), (10, true, 10), (11, true, 90), (12, true, 100), (17, true, 90), (18, true, 10), (19, true, 100), (20, true, 38), (21, true, 76), (22, true, 76), (23, true, 38), (24, true, 152), (25, true, 10), (26, true, 90), (27, true, 100), (28, true, 20), (29, true, 80), (30, true, 100), (31, true, 100), (32, true, 10), (33, true, 90), (34, true, 190), (35, true, 38), (36, true, 228), (37, true, 152), (38, true, 38), (39, true, 190), (40, true, 152), (41, true, 228), (42, true, 40), (43, true, 60), (44, true, 90), (45, true, 10), (46, true, 20), (47, true, 80), (48, true, 100), (49, true, 100), (50, true, 10), (51, true, 90), (52, true, 100), (53, true, 100), (54, true, 100), (55, true, 70), (56, true, 30), (57, true, 20), (58, true, 80), (59, true, 100), (60, true, 100), (61, true, 5), (62, true, 90), (63, true, 190), (64, true, 120), (65, true, 190), (66, true, 90), (67, true, 190), (68, true, 190), (69, true, 190), (70, true, 190), (71, true, 190), (72, true, 190), (75, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t4_sparse0)
    (cert := [(13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (74, false, 1), (75, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
