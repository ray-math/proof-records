import ProofLab.Erdos1011N41S10A5L5R255J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], some (1 : Int), none⟩, ⟨[(980, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], some (1 : Int), none⟩, ⟨[(980, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 10), (3, true, 5), (4, true, 10), (5, true, 5), (9, true, 5), (11, true, 5), (12, true, 10), (13, true, 5), (14, true, 5), (15, true, 10), (16, true, 10), (17, true, 5), (19, true, 5), (20, true, 5), (21, true, 30), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 150), (30, true, 10), (31, true, 40), (33, true, 20), (34, true, 20), (35, true, 17), (36, true, 17), (37, true, 6), (38, true, 7), (39, true, 7), (40, true, 15), (41, true, 25), (42, true, 3), (43, true, 3), (44, true, 40), (46, true, 40), (48, true, 40), (51, true, 10), (52, true, 10), (53, true, 20), (54, true, 12), (55, true, 12), (56, true, 16), (59, true, 2), (60, true, 2), (61, true, 20), (63, true, 5), (64, true, 5), (65, true, 10), (66, true, 5), (67, true, 10), (72, false, 10), (85, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], some (1 : Int), none⟩, ⟨[(980, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(716, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(916, (1 : Int))], some (1 : Int), none⟩, ⟨[(920, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(952, (1 : Int))], some (1 : Int), none⟩, ⟨[(972, (1 : Int))], some (1 : Int), none⟩, ⟨[(980, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t4_sparse0)
    (cert := [(0, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 30), (29, true, 3), (30, true, 1), (32, true, 8), (33, true, 4), (34, true, 4), (35, true, 2), (36, true, 2), (37, true, 4), (40, true, 2), (41, true, 6), (45, true, 8), (47, true, 8), (49, true, 5), (50, true, 3), (51, true, 8), (54, true, 4), (55, true, 4), (57, true, 2), (58, true, 2), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 2), (66, true, 1), (69, false, 3), (72, false, 1), (85, true, 2), (86, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
