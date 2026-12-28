import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse12)
    (cert := [(0, true, 10), (4, true, 8), (5, true, 6), (6, true, 10), (8, true, 2), (9, true, 2), (10, true, 10), (12, true, 10), (13, true, 2), (15, true, 10), (16, true, 10), (17, true, 6), (18, true, 10), (19, true, 10), (21, true, 8), (25, true, 4), (26, true, 4), (27, true, 4), (33, true, 2), (35, true, 1), (36, true, 6), (37, true, 4), (39, true, 4), (40, true, 10), (41, true, 34), (43, true, 4), (50, true, 9), (51, true, 4), (52, true, 6), (53, true, 6), (54, true, 2), (58, true, 14), (60, true, 8), (61, true, 6), (62, true, 6), (63, true, 2), (64, true, 8), (68, true, 9), (71, true, 8), (73, true, 1), (78, true, 9), (79, true, 4), (80, true, 1), (81, true, 4), (82, true, 2), (83, true, 6), (84, true, 6), (85, true, 4), (87, true, 4), (89, true, 8), (90, true, 4), (91, true, 8), (92, true, 2), (93, true, 2), (94, true, 4), (97, true, 1), (98, true, 8), (101, true, 8), (102, true, 2), (103, true, 10), (105, true, 10), (106, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse12)
    (cert := [(1, true, 6), (2, true, 3), (3, true, 6), (4, true, 4), (5, true, 3), (7, true, 3), (11, true, 3), (13, true, 2), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 6), (19, true, 6), (20, true, 3), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 4), (28, true, 10), (29, true, 10), (30, true, 6), (31, true, 4), (32, true, 10), (34, true, 22), (38, true, 142), (40, true, 94), (42, true, 6), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 6), (48, true, 4), (49, true, 22), (52, true, 6), (54, true, 6), (55, true, 88), (56, true, 10), (57, true, 6), (59, true, 6), (61, true, 6), (62, true, 6), (65, true, 10), (66, true, 10), (67, true, 22), (69, true, 10), (70, true, 10), (72, true, 22), (74, true, 2), (75, true, 6), (76, true, 2), (77, true, 22), (79, true, 22), (83, true, 6), (84, true, 6), (86, true, 6), (87, true, 6), (88, true, 76), (95, true, 4), (96, true, 2), (99, true, 2), (100, true, 6), (104, true, 88), (105, true, 94), (106, true, 6), (108, false, 88), (109, false, 142)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
