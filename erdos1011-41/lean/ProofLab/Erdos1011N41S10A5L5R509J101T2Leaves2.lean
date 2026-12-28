import ProofLab.Erdos1011N41S10A5L5R509J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse2)
    (cert := [(0, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (16, true, 10), (17, true, 10), (22, true, 5), (23, true, 5), (25, true, 40), (26, true, 25), (27, true, 25), (32, true, 25), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 25), (38, true, 190), (41, true, 75), (42, true, 40), (45, true, 75), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 25), (63, true, 36), (64, true, 31), (65, true, 8), (68, true, 50), (69, true, 40), (70, true, 50), (71, true, 25), (72, true, 6), (73, true, 69), (76, true, 50), (77, true, 65), (78, true, 50), (79, true, 21), (80, true, 31), (81, true, 38), (82, true, 2), (83, true, 25), (84, true, 25), (85, true, 25), (88, false, 40), (90, true, 15), (91, false, 65), (92, false, 215)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (7, true, 5), (10, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (24, true, 5), (25, true, 30), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (39, true, 18), (40, true, 4), (41, true, 18), (43, true, 10), (44, true, 20), (45, true, 10), (46, true, 210), (47, true, 40), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 40), (53, true, 10), (54, true, 10), (55, true, 20), (56, true, 40), (60, true, 80), (63, true, 20), (65, true, 20), (66, true, 4), (67, true, 4), (72, true, 20), (73, true, 20), (74, true, 4), (75, true, 4), (79, true, 6), (80, true, 6), (86, true, 20), (93, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
