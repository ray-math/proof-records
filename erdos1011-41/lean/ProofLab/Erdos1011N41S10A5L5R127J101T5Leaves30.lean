import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse30)
    (cert := [(36, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (101, false, 1), (105, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse30)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 34), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 34), (21, true, 11), (22, true, 12), (23, true, 11), (24, true, 11), (25, true, 12), (26, true, 12), (27, true, 34), (28, true, 12), (29, true, 12), (30, true, 34), (31, true, 10), (32, true, 2), (33, true, 34), (34, true, 34), (35, true, 48), (37, true, 22), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 4), (42, true, 8), (43, true, 34), (44, true, 11), (45, true, 12), (46, true, 11), (47, true, 11), (48, true, 12), (49, true, 10), (50, true, 2), (51, true, 34), (52, true, 12), (53, true, 12), (54, true, 34), (55, true, 10), (56, true, 2), (57, true, 34), (58, true, 18), (59, true, 16), (60, true, 11), (61, true, 12), (62, true, 11), (63, true, 11), (64, true, 12), (65, true, 12), (66, true, 34), (67, true, 12), (68, true, 12), (69, true, 34), (70, true, 12), (71, true, 34), (72, true, 34), (73, true, 12), (74, true, 22), (75, true, 11), (76, true, 12), (77, true, 34), (78, true, 22), (79, true, 11), (80, true, 22), (81, true, 11), (85, true, 12), (86, true, 34), (87, true, 34), (88, true, 12), (89, true, 34), (90, true, 34), (91, true, 22), (92, true, 4), (93, true, 8), (94, true, 1), (95, true, 10), (96, true, 22), (97, true, 22), (98, true, 10), (99, true, 22), (101, true, 22), (102, false, 48), (104, false, 266), (106, false, 334), (107, false, 276)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse30_subset r hr


end ProofLab.Erdos1011N41
