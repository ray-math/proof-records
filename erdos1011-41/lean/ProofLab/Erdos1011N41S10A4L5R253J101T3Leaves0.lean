import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (3, true, 12), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 105), (10, true, 18), (11, true, 30), (13, true, 18), (14, true, 16), (15, true, 48), (16, true, 30), (17, true, 18), (18, true, 14), (19, true, 2), (21, true, 16), (25, true, 48), (26, true, 135), (27, true, 75), (31, true, 30), (32, true, 12), (33, true, 6), (34, true, 18), (35, true, 30), (36, true, 16), (37, true, 14), (38, true, 2), (39, true, 16), (40, true, 2), (41, true, 14), (42, true, 10), (43, true, 6), (44, true, 18), (46, true, 30), (47, true, 4), (48, true, 12), (49, true, 48), (51, true, 3), (52, true, 69), (53, true, 24), (54, true, 48), (58, true, 27), (59, true, 39), (60, true, 30), (61, true, 16), (62, true, 16), (63, true, 16), (65, true, 16), (66, true, 16), (67, true, 8), (68, true, 8), (69, true, 12), (70, true, 4), (71, true, 48), (74, true, 96), (76, true, 8), (77, true, 16), (78, true, 30), (79, true, 30), (80, true, 30), (81, true, 14), (82, true, 30), (83, true, 30), (88, false, 16), (89, false, 16), (90, false, 16), (91, false, 135), (94, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(454, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(492, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (9, true, 42), (12, true, 30), (14, true, 28), (15, true, 42), (16, true, 42), (18, true, 14), (20, true, 14), (22, true, 28), (23, true, 6), (24, true, 36), (26, true, 42), (28, true, 72), (29, true, 72), (30, true, 114), (32, true, 42), (35, true, 42), (36, true, 28), (37, true, 14), (38, true, 14), (39, true, 28), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (45, true, 30), (46, true, 12), (47, true, 28), (49, true, 36), (50, true, 6), (51, true, 36), (52, true, 6), (53, true, 42), (55, true, 30), (56, true, 12), (57, true, 30), (60, true, 54), (61, true, 28), (62, true, 28), (63, true, 28), (64, true, 14), (65, true, 14), (66, true, 28), (67, true, 14), (68, true, 14), (69, true, 28), (72, true, 42), (73, true, 66), (75, true, 18), (76, true, 14), (77, true, 7), (78, true, 42), (79, true, 42), (80, true, 42), (81, true, 14), (83, true, 42), (88, false, 28), (89, false, 28), (90, false, 28), (91, false, 42), (94, true, 258)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
