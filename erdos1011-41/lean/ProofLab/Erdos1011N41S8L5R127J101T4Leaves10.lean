import ProofLab.Erdos1011N41S8L5R127J101T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse10)
    (cert := [(0, true, 50), (3, true, 30), (4, true, 12), (5, true, 30), (7, true, 36), (8, true, 30), (11, true, 20), (14, true, 20), (15, true, 12), (18, true, 18), (20, true, 10), (21, true, 10), (23, true, 30), (24, true, 48), (28, true, 14), (29, true, 2), (30, true, 50), (31, true, 284), (34, true, 66), (35, true, 20), (39, true, 12), (43, true, 20), (45, true, 20), (46, true, 20), (50, true, 12), (54, true, 20), (56, true, 20), (57, true, 20), (59, true, 12), (62, true, 12), (64, true, 18), (65, true, 18), (66, true, 6), (68, true, 30), (71, true, 18), (72, true, 20), (74, true, 38), (76, true, 50), (78, true, 3), (79, true, 12), (81, true, 50), (82, true, 50), (83, true, 38), (84, true, 50), (85, true, 50), (86, true, 30), (87, true, 20), (91, true, 18), (92, false, 332), (93, true, 30)])
    (bcert := [(102, false, 18), (108, false, 18), (116, false, 18), (118, false, 6), (236, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J101t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 101 4 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J101t4_sparse10)
    (cert := [(0, true, 26), (1, true, 15), (2, true, 44), (3, true, 42), (6, true, 3), (9, true, 21), (10, true, 3), (11, true, 2), (12, true, 21), (13, true, 3), (14, true, 2), (15, true, 24), (16, true, 21), (17, true, 3), (18, true, 42), (19, true, 42), (20, true, 2), (22, true, 368), (24, true, 24), (25, true, 21), (26, true, 24), (27, true, 5), (29, true, 6), (30, true, 18), (32, true, 26), (33, true, 24), (36, true, 21), (37, true, 2), (38, true, 45), (40, true, 5), (41, true, 26), (42, true, 5), (44, true, 2), (47, true, 21), (48, true, 2), (49, true, 45), (51, true, 5), (52, true, 26), (53, true, 5), (55, true, 2), (58, true, 45), (60, true, 2), (61, true, 16), (62, true, 8), (63, true, 69), (67, true, 5), (69, true, 50), (70, true, 5), (73, true, 2), (75, true, 21), (77, true, 3), (80, true, 12), (81, true, 26), (82, true, 26), (83, true, 23), (84, true, 47), (85, true, 47), (86, true, 21), (88, true, 2), (89, true, 3), (90, true, 21), (91, true, 84), (92, true, 2), (93, false, 368)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
