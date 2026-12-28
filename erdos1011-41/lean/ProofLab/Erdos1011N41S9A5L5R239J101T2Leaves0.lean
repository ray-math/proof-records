import ProofLab.Erdos1011N41S9A5L5R239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse0)
    (cert := [(0, true, 85), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 15), (9, true, 15), (10, true, 35), (11, true, 5), (12, true, 10), (13, true, 35), (14, true, 15), (15, true, 70), (16, true, 15), (17, true, 15), (18, true, 5), (19, true, 10), (20, true, 15), (21, true, 15), (22, true, 15), (23, true, 15), (24, true, 15), (25, true, 15), (26, true, 70), (27, true, 70), (28, true, 15), (29, true, 74), (30, true, 74), (31, true, 62), (32, true, 35), (33, true, 15), (34, true, 15), (35, true, 35), (36, true, 15), (37, true, 15), (38, true, 35), (39, true, 35), (40, true, 35), (41, true, 70), (42, true, 35), (43, true, 35), (44, true, 35), (45, true, 15), (46, true, 15), (50, true, 70), (51, true, 10), (52, true, 5), (53, true, 74), (54, true, 62), (55, true, 74), (56, true, 59), (57, true, 144), (58, true, 55), (59, true, 15), (60, true, 15), (61, true, 15), (62, true, 15), (63, true, 5), (64, true, 10), (65, true, 15), (66, true, 15), (67, true, 35), (68, true, 35), (69, true, 85), (70, true, 85), (71, true, 85), (72, true, 85), (73, true, 50), (74, true, 70), (75, true, 15), (76, false, 15), (78, false, 35), (79, false, 15), (80, false, 35), (81, false, 35), (82, false, 15), (83, false, 35), (84, false, 175)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(460, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse0)
    (cert := [(38, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (80, false, 1), (84, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
