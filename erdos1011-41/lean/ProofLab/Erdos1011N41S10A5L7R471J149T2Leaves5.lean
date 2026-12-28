import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse5)
    (cert := [(6, true, 18), (7, true, 4), (8, true, 14), (15, true, 4), (16, true, 14), (35, true, 54), (37, true, 18), (39, true, 18), (42, true, 4), (43, true, 22), (44, true, 8), (45, true, 2), (46, true, 18), (48, true, 18), (52, true, 18), (56, true, 18), (59, true, 18), (68, true, 18), (69, true, 8), (70, true, 2), (71, true, 8), (72, true, 22), (73, true, 14), (74, true, 22), (75, true, 22), (76, true, 18), (86, true, 9), (95, false, 18), (96, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R471J149t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse5)
    (cert := [(0, true, 225), (1, true, 153), (2, true, 225), (3, true, 153), (4, true, 153), (5, true, 153), (6, true, 153), (7, true, 26), (8, true, 280), (9, true, 72), (10, true, 54), (11, true, 18), (12, true, 72), (13, true, 72), (14, true, 72), (15, true, 26), (16, true, 280), (17, true, 9), (18, true, 63), (19, true, 72), (20, true, 63), (21, true, 9), (22, true, 72), (23, true, 72), (24, true, 72), (25, true, 72), (26, true, 9), (27, true, 63), (28, true, 36), (29, true, 36), (30, true, 54), (31, true, 18), (32, true, 9), (33, true, 63), (34, true, 72), (36, true, 459), (37, true, 306), (38, true, 306), (39, true, 306), (40, true, 153), (41, true, 153), (42, true, 26), (43, true, 332), (44, true, 52), (45, true, 202), (46, true, 1665), (47, true, 72), (48, true, 306), (49, true, 72), (50, true, 72), (51, true, 72), (53, true, 153), (54, true, 153), (55, true, 306), (57, true, 153), (58, true, 153), (60, true, 72), (61, true, 72), (62, true, 72), (63, true, 72), (64, true, 72), (65, true, 72), (66, true, 72), (67, true, 72), (68, true, 306), (69, true, 52), (70, true, 202), (71, true, 52), (72, true, 332), (73, true, 280), (74, true, 107), (75, true, 179), (76, true, 234), (77, true, 72), (78, true, 72), (79, true, 72), (80, true, 72), (81, true, 72), (82, true, 72), (83, true, 72), (84, true, 72), (85, true, 72), (86, true, 153), (87, true, 225), (88, true, 225), (89, true, 225), (90, true, 225), (91, true, 153), (92, true, 72), (93, false, 306), (94, true, 306), (95, false, 1665), (96, true, 459)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R471J149t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
