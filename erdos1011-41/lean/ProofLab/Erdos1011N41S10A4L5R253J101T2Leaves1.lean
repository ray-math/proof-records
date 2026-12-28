import ProofLab.Erdos1011N41S10A4L5R253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 2 ++ [⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 2 ++ [⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t2_sparse1)
    (cert := [(7, true, 24), (13, true, 6), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 6), (27, true, 6), (28, true, 24), (32, true, 6), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 2), (44, true, 18), (46, true, 6), (47, true, 24), (50, true, 2), (52, true, 6), (53, true, 2), (54, true, 14), (55, true, 6), (57, true, 12), (71, true, 6), (74, true, 12), (77, true, 3), (84, true, 18), (85, false, 24), (86, true, 2), (87, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 2 ++ [⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 2 ++ [⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t2_sparse1)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 14), (4, true, 13), (5, true, 18), (6, true, 18), (8, true, 18), (9, true, 18), (10, true, 4), (11, true, 5), (12, true, 45), (14, true, 8), (17, true, 18), (18, true, 18), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 5), (24, true, 3), (25, true, 8), (26, true, 18), (29, true, 63), (30, true, 63), (31, true, 63), (32, true, 18), (34, true, 18), (37, true, 8), (38, true, 8), (39, true, 1), (40, true, 7), (41, true, 7), (42, true, 1), (43, true, 8), (44, true, 90), (45, true, 18), (47, true, 54), (48, true, 63), (49, true, 63), (50, true, 63), (51, true, 8), (52, true, 18), (54, true, 36), (56, true, 18), (58, true, 36), (59, true, 2), (60, true, 6), (61, true, 4), (62, true, 4), (63, true, 8), (64, true, 1), (65, true, 7), (66, true, 8), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 8), (72, true, 18), (73, true, 27), (75, true, 9), (76, true, 4), (77, true, 5), (78, true, 18), (79, true, 18), (80, true, 10), (81, true, 18), (82, true, 18), (83, true, 18), (84, true, 90), (85, false, 54), (86, true, 189), (87, true, 189)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
