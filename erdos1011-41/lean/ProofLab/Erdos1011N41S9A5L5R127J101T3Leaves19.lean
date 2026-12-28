import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse19)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (4, true, 72), (5, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (12, true, 18), (13, true, 18), (14, true, 6), (15, true, 6), (16, true, 18), (17, true, 12), (20, true, 24), (21, true, 24), (22, true, 24), (24, true, 20), (26, true, 18), (27, true, 18), (28, true, 72), (29, true, 18), (31, true, 12), (38, true, 20), (40, true, 42), (44, true, 42), (48, true, 36), (49, true, 3), (50, true, 9), (51, true, 9), (52, true, 27), (53, true, 12), (54, true, 24), (58, true, 20), (61, true, 12), (63, true, 8), (66, true, 12), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 16), (71, true, 6), (73, true, 2), (74, true, 4), (75, true, 24), (78, true, 24), (79, true, 24), (80, true, 24), (81, true, 72), (83, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse19)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 15), (3, true, 12), (5, true, 15), (6, true, 3), (7, true, 3), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 4), (12, true, 9), (13, true, 9), (16, true, 9), (18, true, 4), (19, true, 4), (20, true, 18), (21, true, 111), (22, true, 111), (23, true, 90), (24, true, 22), (25, true, 3), (26, true, 9), (27, true, 9), (29, true, 9), (30, true, 6), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 18), (39, true, 9), (40, true, 15), (41, true, 3), (42, true, 4), (43, true, 3), (44, true, 9), (45, true, 15), (46, true, 12), (47, true, 6), (50, true, 12), (51, true, 15), (53, true, 18), (55, true, 4), (56, true, 4), (57, true, 22), (59, true, 4), (60, true, 4), (62, true, 22), (64, true, 2), (65, true, 2), (66, true, 6), (67, true, 16), (69, true, 22), (72, true, 4), (73, true, 5), (75, true, 18), (76, true, 3), (77, true, 89), (78, true, 108), (79, true, 111), (80, true, 18), (81, true, 236), (84, false, 94), (85, false, 3), (86, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
