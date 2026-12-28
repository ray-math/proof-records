import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse17)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 14), (3, true, 20), (5, true, 20), (6, true, 10), (8, true, 10), (10, true, 20), (11, true, 6), (12, true, 10), (13, true, 20), (14, true, 10), (15, true, 10), (19, true, 20), (22, true, 20), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 8), (28, true, 6), (29, true, 20), (30, true, 76), (32, true, 10), (34, true, 10), (35, true, 10), (37, true, 20), (40, true, 14), (42, true, 30), (44, true, 12), (45, true, 12), (46, true, 6), (47, true, 20), (49, true, 6), (50, true, 8), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 20), (58, true, 20), (59, true, 12), (60, true, 12), (61, true, 6), (62, true, 2), (63, true, 22), (68, true, 10), (69, true, 14), (72, true, 14), (73, true, 2), (74, true, 12), (76, true, 7), (77, true, 3), (78, true, 6), (79, true, 20), (80, true, 20), (81, true, 20), (83, false, 20), (84, false, 10), (88, true, 20), (89, false, 86)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩, ⟨[(904, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse17)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (9, true, 2), (12, true, 2), (16, true, 2), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 11), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (28, true, 2), (29, true, 2), (31, true, 1), (32, true, 1), (33, true, 17), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 1), (39, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (46, true, 3), (48, true, 2), (51, true, 2), (52, true, 3), (56, true, 2), (57, true, 10), (61, true, 3), (63, true, 2), (64, true, 11), (65, true, 11), (66, true, 1), (67, true, 3), (68, true, 1), (70, true, 2), (71, true, 2), (75, true, 2), (76, true, 1), (78, true, 2), (80, true, 2), (81, true, 2), (83, false, 2), (84, false, 1), (85, true, 26), (88, true, 4), (90, false, 12), (91, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse17_subset r hr


end ProofLab.Erdos1011N41
