import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 70), (2, true, 70), (5, true, 100), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 100), (11, true, 100), (12, true, 100), (13, true, 100), (14, true, 100), (15, true, 20), (16, true, 10), (17, true, 30), (18, true, 30), (19, true, 70), (20, true, 70), (21, true, 70), (22, true, 30), (23, true, 30), (24, true, 20), (25, true, 10), (26, true, 5), (27, true, 30), (28, true, 100), (29, true, 70), (30, true, 65), (32, true, 70), (33, true, 520), (35, true, 30), (36, true, 30), (37, true, 30), (39, true, 5), (40, true, 30), (41, true, 72), (42, true, 72), (43, true, 66), (44, true, 32), (45, true, 72), (46, true, 106), (47, true, 72), (48, true, 172), (49, true, 40), (52, true, 210), (55, true, 170), (56, true, 5), (58, true, 30), (59, true, 5), (60, true, 30), (61, true, 5), (62, true, 5), (63, true, 85), (64, true, 60), (65, true, 30), (66, true, 5), (67, true, 65), (68, true, 100), (69, true, 100), (70, true, 70), (71, true, 70), (72, true, 30), (73, true, 100), (74, true, 65), (75, false, 590)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 6), (7, true, 12), (8, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (19, true, 6), (20, true, 6), (21, true, 6), (26, true, 1), (28, true, 11), (29, true, 6), (30, true, 12), (31, true, 18), (34, true, 6), (38, true, 1), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 18), (50, true, 12), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 12), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 1), (63, true, 10), (64, true, 3), (66, true, 1), (67, true, 5), (69, true, 12), (70, true, 12), (73, true, 11), (74, true, 12), (78, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
