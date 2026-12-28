import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse8)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (13, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (20, true, 4), (23, true, 4), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 4), (32, true, 4), (33, true, 80), (38, true, 4), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 14), (50, true, 10), (51, true, 4), (52, true, 10), (56, true, 4), (57, true, 4), (58, true, 14), (60, true, 10), (63, true, 10), (64, true, 10), (68, true, 10), (74, true, 4), (75, true, 4), (76, true, 14), (78, true, 4), (79, true, 14), (83, true, 2), (85, true, 10), (86, true, 2), (88, true, 4), (89, true, 1), (90, true, 6), (91, true, 10), (93, false, 80), (95, true, 20), (96, true, 30), (97, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], some (1 : Int), none⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse8)
    (cert := [(0, true, 28), (1, true, 28), (3, true, 28), (4, true, 28), (6, true, 28), (8, true, 28), (9, true, 130), (10, true, 28), (11, true, 45), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 28), (19, true, 56), (21, true, 42), (22, true, 42), (24, true, 42), (25, true, 42), (30, true, 28), (31, true, 28), (32, true, 28), (34, true, 28), (35, true, 42), (36, true, 466), (37, true, 42), (39, true, 42), (43, true, 42), (48, true, 84), (49, true, 74), (50, true, 52), (53, true, 126), (54, true, 56), (55, true, 28), (59, true, 84), (60, true, 29), (61, true, 97), (62, true, 127), (65, true, 84), (66, true, 26), (67, true, 16), (68, true, 45), (69, true, 45), (70, true, 36), (71, true, 17), (72, true, 42), (73, true, 42), (77, true, 84), (80, true, 28), (81, true, 28), (82, true, 28), (84, true, 84), (87, true, 42), (91, true, 28), (92, true, 28), (93, true, 28), (94, false, 466), (95, false, 211), (96, false, 101), (97, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
