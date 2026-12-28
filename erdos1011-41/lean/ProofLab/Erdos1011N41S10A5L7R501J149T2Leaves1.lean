import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse1)
    (cert := [(0, true, 42), (1, true, 18), (2, true, 51), (3, true, 52), (4, true, 2), (5, true, 31), (6, true, 52), (7, true, 10), (8, true, 42), (9, true, 10), (10, true, 52), (12, true, 52), (13, true, 30), (14, true, 42), (15, true, 22), (16, true, 10), (17, true, 10), (18, true, 21), (20, true, 21), (21, true, 10), (22, true, 42), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 21), (30, true, 10), (31, true, 8), (32, true, 2), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 6), (38, true, 4), (39, true, 10), (41, true, 10), (43, true, 2), (44, true, 8), (45, true, 10), (46, true, 458), (47, true, 42), (48, true, 10), (49, true, 10), (51, true, 52), (53, true, 1), (54, true, 20), (55, true, 10), (56, true, 21), (59, true, 31), (60, true, 32), (61, true, 21), (62, true, 21), (63, true, 21), (65, true, 42), (66, true, 42), (67, true, 10), (71, true, 52), (73, true, 41), (74, true, 11), (75, true, 11), (76, true, 31), (77, true, 52), (78, true, 11), (79, true, 31), (81, true, 42), (82, true, 94), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 21), (87, true, 10), (88, true, 21), (89, true, 11), (90, true, 52), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (97, true, 2), (98, true, 8), (99, true, 10), (100, true, 10), (101, true, 21), (103, true, 42), (104, true, 52), (105, true, 52), (106, true, 42), (107, true, 10), (112, false, 458), (113, true, 42), (115, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse1)
    (cert := [(0, true, 42), (1, true, 8), (3, true, 52), (4, true, 12), (6, true, 52), (7, true, 10), (8, true, 42), (9, true, 10), (10, true, 52), (11, true, 30), (12, true, 52), (13, true, 30), (14, true, 42), (15, true, 22), (16, true, 10), (17, true, 10), (18, true, 21), (19, true, 21), (21, true, 10), (23, true, 42), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 21), (29, true, 8), (30, true, 2), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 8), (38, true, 2), (40, true, 10), (41, true, 2), (42, true, 8), (43, true, 10), (45, true, 10), (46, true, 406), (48, true, 10), (50, true, 10), (51, true, 52), (52, true, 21), (55, true, 10), (57, true, 21), (58, true, 10), (59, true, 22), (60, true, 31), (61, true, 21), (62, true, 21), (64, true, 21), (65, true, 42), (67, true, 10), (68, true, 42), (69, true, 52), (70, true, 42), (71, true, 52), (72, true, 2), (73, true, 50), (76, true, 42), (77, true, 52), (78, true, 42), (80, true, 40), (81, true, 2), (82, true, 94), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 21), (87, true, 10), (88, true, 21), (89, true, 11), (90, true, 52), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 8), (96, true, 2), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 21), (102, true, 42), (103, true, 42), (104, true, 52), (105, true, 10), (106, true, 42), (107, true, 10), (112, false, 406), (114, true, 136)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
