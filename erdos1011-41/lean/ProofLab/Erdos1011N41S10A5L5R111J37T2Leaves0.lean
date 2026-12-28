import ProofLab.Erdos1011N41S10A5L5R111J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(806, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩, ⟨[(822, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(950, (1 : Int))], some (1 : Int), none⟩, ⟨[(1062, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(806, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩, ⟨[(822, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(950, (1 : Int))], some (1 : Int), none⟩, ⟨[(1062, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t2_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (5, true, 84), (6, true, 42), (7, true, 42), (8, true, 42), (10, true, 40), (11, true, 42), (12, true, 42), (13, true, 32), (14, true, 42), (16, true, 2), (17, true, 42), (18, true, 10), (19, true, 22), (20, true, 42), (21, true, 2), (22, true, 20), (23, true, 10), (24, true, 42), (25, true, 2), (26, true, 602), (28, true, 42), (29, true, 2), (31, true, 42), (34, true, 74), (36, true, 74), (38, true, 38), (39, true, 6), (40, true, 42), (42, true, 2), (44, true, 74), (45, true, 74), (47, true, 44), (48, true, 6), (50, true, 38), (52, true, 74), (53, true, 42), (54, true, 2), (56, true, 34), (57, true, 42), (59, true, 42), (61, true, 74), (62, true, 32), (63, true, 42), (64, true, 74), (66, true, 32), (67, true, 42), (68, true, 42), (69, true, 2), (70, true, 36), (71, true, 40), (72, true, 4), (73, true, 38), (74, true, 22), (76, true, 15), (77, true, 42), (78, true, 42), (79, true, 42), (80, false, 42), (94, false, 602)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(806, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩, ⟨[(822, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(950, (1 : Int))], some (1 : Int), none⟩, ⟨[(1062, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(694, (1 : Int))], some (1 : Int), none⟩, ⟨[(806, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(814, (1 : Int))], some (1 : Int), none⟩, ⟨[(822, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(942, (1 : Int))], some (1 : Int), none⟩, ⟨[(950, (1 : Int))], some (1 : Int), none⟩, ⟨[(1062, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t2_sparse0)
    (cert := [(0, true, 66), (1, true, 50), (2, true, 66), (3, true, 16), (4, true, 16), (6, true, 66), (7, true, 66), (8, true, 66), (9, true, 66), (10, true, 28), (12, true, 66), (13, true, 22), (14, true, 66), (15, true, 22), (17, true, 38), (22, true, 20), (23, true, 18), (24, true, 66), (25, true, 22), (27, true, 66), (28, true, 66), (30, true, 22), (31, true, 66), (32, true, 28), (33, true, 2), (35, true, 8), (37, true, 38), (38, true, 44), (39, true, 44), (40, true, 66), (41, true, 22), (43, true, 38), (46, true, 38), (47, true, 88), (49, true, 88), (51, true, 38), (54, true, 22), (55, true, 66), (56, true, 44), (57, true, 66), (58, true, 22), (59, true, 44), (60, true, 38), (62, true, 12), (63, true, 26), (65, true, 38), (66, true, 10), (67, true, 28), (68, true, 66), (69, true, 22), (70, true, 22), (71, true, 44), (72, true, 66), (73, true, 44), (74, true, 19), (75, true, 25), (77, true, 66), (78, true, 66), (79, true, 66), (80, false, 66), (94, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
