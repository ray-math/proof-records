import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse8)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 8), (14, true, 2), (15, true, 2), (16, true, 2), (19, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 2), (29, true, 1), (32, true, 24), (34, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (40, true, 3), (42, true, 6), (45, true, 2), (47, true, 1), (49, true, 2), (51, true, 2), (55, true, 1), (56, true, 1), (57, true, 3), (58, true, 1), (59, true, 1), (60, true, 3), (61, true, 1), (62, true, 2), (64, true, 1), (65, true, 3), (67, true, 2), (69, true, 2), (70, true, 2), (71, true, 6), (72, true, 2), (79, true, 1), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 12), (88, false, 24), (89, true, 2), (90, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse8)
    (cert := [(0, true, 5), (1, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (13, true, 5), (14, true, 5), (17, true, 5), (18, true, 5), (20, true, 2), (21, true, 2), (22, true, 2), (28, true, 5), (29, true, 5), (30, true, 2), (31, true, 2), (32, true, 30), (33, true, 2), (34, true, 2), (39, true, 5), (40, true, 5), (41, true, 2), (43, true, 20), (44, true, 3), (45, true, 3), (46, true, 6), (48, true, 17), (50, true, 4), (51, true, 3), (52, true, 3), (53, true, 6), (54, true, 4), (57, true, 10), (60, true, 10), (63, true, 5), (64, true, 5), (65, true, 10), (66, true, 3), (67, true, 3), (68, true, 6), (72, true, 4), (73, true, 4), (74, true, 2), (75, true, 4), (76, true, 1), (77, true, 1), (78, true, 2), (80, true, 3), (81, true, 5), (82, true, 5), (86, true, 5), (88, false, 30), (90, true, 20), (91, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
