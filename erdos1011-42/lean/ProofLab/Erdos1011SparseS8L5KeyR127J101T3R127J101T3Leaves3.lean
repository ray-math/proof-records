import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse3)
    (cert := [(0, true, 82), (4, true, 82), (5, true, 82), (6, true, 82), (8, true, 82), (9, true, 132), (13, true, 302), (16, true, 30), (18, true, 14), (20, true, 220), (22, true, 14), (24, true, 82), (25, true, 80), (28, true, 82), (30, true, 214), (32, true, 294), (33, true, 212), (38, true, 30), (39, true, 14), (44, true, 14), (46, true, 30), (48, true, 14), (53, true, 14), (55, true, 30), (57, true, 14), (60, true, 30), (61, true, 52), (62, true, 52), (63, true, 8), (65, true, 14), (66, true, 40), (68, true, 56), (70, true, 68), (71, true, 12), (72, true, 14), (75, true, 80), (78, true, 96), (81, true, 25), (82, true, 14), (83, true, 2), (85, true, 82), (86, true, 82), (87, true, 82), (88, true, 52), (89, true, 302), (90, true, 82), (92, false, 220), (94, true, 82), (95, true, 146), (96, false, 426), (98, true, 302)])
    (bcert := [(102, false, 66), (108, false, 66), (110, false, 50), (116, false, 66), (230, false, 68), (236, false, 66)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse3)
    (cert := [(0, true, 122), (4, true, 36), (5, true, 122), (6, true, 102), (8, true, 122), (9, true, 156), (11, true, 122), (12, true, 122), (17, true, 48), (19, true, 4), (20, true, 16), (23, true, 4), (24, true, 122), (28, true, 118), (30, true, 274), (31, true, 4), (32, true, 274), (33, true, 152), (37, true, 48), (40, true, 4), (45, true, 4), (47, true, 48), (48, true, 4), (52, true, 4), (54, true, 48), (56, true, 4), (60, true, 48), (61, true, 74), (62, true, 70), (63, true, 26), (64, true, 4), (66, true, 118), (67, true, 8), (69, true, 82), (73, true, 4), (75, true, 82), (79, true, 126), (81, true, 17), (82, true, 4), (83, true, 40), (85, true, 122), (86, true, 122), (87, true, 122), (88, true, 122), (89, true, 90), (90, true, 122), (92, false, 16), (94, true, 122), (95, true, 74), (96, false, 430), (97, true, 244)])
    (bcert := [(102, false, 78), (108, false, 78), (110, false, 34), (116, false, 78), (230, false, 200), (236, false, 82)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse3)
    (cert := [(0, true, 8), (1, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (10, true, 2), (14, true, 2), (17, true, 6), (21, true, 2), (24, true, 6), (25, true, 6), (26, true, 38), (28, true, 6), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 6), (34, true, 6), (35, true, 2), (37, true, 6), (41, true, 2), (42, true, 2), (43, true, 2), (46, true, 6), (49, true, 2), (50, true, 2), (51, true, 2), (54, true, 4), (55, true, 2), (58, true, 6), (61, true, 12), (66, true, 6), (74, true, 2), (76, true, 2), (77, true, 8), (84, true, 3), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 2), (90, true, 6), (91, true, 2), (94, true, 6), (97, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse3)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (15, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (34, true, 2), (36, true, 10), (38, true, 2), (47, true, 2), (54, true, 2), (59, true, 2), (62, true, 4), (66, true, 2), (80, true, 2), (84, true, 1), (86, true, 2), (89, true, 2), (90, true, 2), (94, true, 2), (97, true, 2), (98, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

