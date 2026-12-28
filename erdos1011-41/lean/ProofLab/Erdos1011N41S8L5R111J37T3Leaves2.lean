import ProofLab.Erdos1011N41S8L5R111J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse2)
    (cert := [(0, true, 15), (1, true, 8), (2, true, 8), (3, true, 1), (4, true, 1), (5, true, 8), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 1), (10, true, 4), (12, true, 7), (14, true, 7), (16, true, 4), (17, true, 36), (19, true, 7), (20, true, 1), (21, true, 6), (22, true, 7), (23, true, 15), (24, true, 8), (25, true, 15), (26, true, 41), (29, true, 7), (30, true, 11), (31, true, 1), (32, true, 8), (37, true, 7), (38, true, 1), (39, true, 7), (40, true, 4), (42, true, 7), (45, true, 7), (46, true, 7), (47, true, 8), (49, true, 4), (50, true, 5), (51, true, 3), (53, true, 4), (54, true, 7), (55, true, 7), (56, true, 7), (58, true, 4), (59, true, 4), (60, true, 15), (61, true, 15), (62, true, 8), (63, true, 7), (69, false, 36), (70, true, 15), (71, true, 4), (72, true, 15), (74, false, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t3_sparse2)
    (cert := [(0, true, 121), (2, true, 133), (4, true, 76), (5, true, 133), (6, true, 106), (7, true, 54), (9, true, 27), (10, true, 53), (11, true, 27), (12, true, 15), (13, true, 27), (15, true, 15), (16, true, 53), (17, true, 328), (18, true, 27), (19, true, 15), (21, true, 42), (22, true, 15), (23, true, 106), (24, true, 121), (25, true, 133), (27, true, 106), (28, true, 42), (30, true, 68), (31, true, 91), (32, true, 106), (33, true, 15), (34, true, 32), (35, true, 10), (36, true, 15), (38, true, 79), (39, true, 27), (40, true, 53), (41, true, 27), (43, true, 5), (44, true, 37), (47, true, 34), (48, true, 57), (49, true, 68), (50, true, 72), (51, true, 34), (52, true, 27), (53, true, 80), (54, true, 15), (55, true, 42), (57, true, 15), (58, true, 53), (59, true, 53), (60, true, 121), (61, true, 148), (62, true, 106), (64, true, 15), (65, true, 27), (67, false, 27), (68, false, 27), (69, false, 328), (70, true, 106), (71, true, 68), (72, true, 133), (74, true, 53)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
