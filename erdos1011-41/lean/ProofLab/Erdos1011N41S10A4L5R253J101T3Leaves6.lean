import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse6)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 64), (3, true, 8), (5, true, 72), (6, true, 28), (7, true, 36), (8, true, 36), (9, true, 36), (11, true, 36), (12, true, 28), (14, true, 18), (16, true, 36), (18, true, 36), (20, true, 18), (21, true, 18), (24, true, 72), (25, true, 72), (26, true, 72), (27, true, 72), (28, true, 18), (29, true, 18), (32, true, 18), (34, true, 36), (38, true, 32), (39, true, 4), (40, true, 36), (43, true, 18), (44, true, 18), (46, true, 18), (48, true, 18), (49, true, 18), (51, true, 20), (53, true, 16), (54, true, 18), (56, true, 28), (57, true, 8), (58, true, 12), (60, true, 60), (62, true, 36), (64, true, 16), (66, true, 56), (68, true, 18), (69, true, 18), (71, true, 18), (73, true, 18), (74, true, 18), (76, true, 18), (78, true, 18), (79, true, 36), (80, true, 32), (81, true, 28), (82, true, 12), (84, true, 9), (85, true, 9), (86, true, 36), (87, true, 36), (88, true, 54), (89, true, 72), (90, true, 72), (91, true, 36), (95, true, 288)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse6)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 28), (5, true, 126), (7, true, 126), (8, true, 126), (10, true, 98), (13, true, 162), (14, true, 56), (15, true, 108), (16, true, 18), (17, true, 72), (18, true, 54), (19, true, 56), (21, true, 56), (22, true, 126), (23, true, 126), (28, true, 56), (29, true, 42), (30, true, 14), (31, true, 14), (32, true, 42), (33, true, 126), (35, true, 288), (36, true, 288), (37, true, 288), (38, true, 126), (41, true, 126), (42, true, 56), (45, true, 56), (47, true, 56), (48, true, 56), (49, true, 14), (50, true, 42), (51, true, 8), (52, true, 54), (53, true, 64), (55, true, 56), (56, true, 108), (57, true, 18), (59, true, 108), (60, true, 126), (61, true, 18), (62, true, 126), (63, true, 216), (65, true, 36), (67, true, 28), (68, true, 28), (69, true, 56), (70, true, 56), (72, true, 14), (73, true, 42), (74, true, 56), (75, true, 56), (77, true, 28), (78, true, 28), (79, true, 126), (83, true, 252), (84, true, 28), (85, true, 35), (86, true, 126), (87, true, 126), (88, true, 70), (89, true, 126), (90, true, 126), (91, true, 126), (92, true, 252), (94, true, 864)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
