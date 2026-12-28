import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse69

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse69)
    (cert := [(0, true, 10), (1, true, 4), (3, true, 10), (4, true, 10), (6, true, 6), (7, true, 10), (9, true, 10), (10, true, 6), (11, true, 4), (12, true, 10), (13, true, 10), (14, true, 4), (15, true, 10), (16, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (28, true, 6), (31, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 74), (39, true, 10), (40, true, 6), (42, true, 74), (44, true, 20), (46, true, 2), (48, true, 4), (49, true, 10), (51, true, 20), (52, true, 10), (54, true, 10), (56, true, 44), (57, true, 10), (59, true, 10), (60, true, 10), (62, true, 2), (64, true, 4), (65, true, 6), (67, true, 6), (69, true, 6), (70, true, 3), (72, true, 2), (74, true, 10), (75, true, 6), (76, true, 10), (77, true, 4), (78, true, 20), (80, true, 84), (81, true, 44), (83, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse69_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf139 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse69)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 2), (19, true, 10), (20, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 122), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (41, true, 8), (43, true, 10), (45, true, 20), (47, true, 8), (49, true, 10), (50, true, 20), (53, true, 10), (54, true, 10), (55, true, 10), (58, true, 20), (61, true, 10), (63, true, 8), (65, true, 8), (66, true, 8), (68, true, 8), (70, true, 3), (71, true, 2), (73, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 20), (80, true, 20), (81, true, 10), (84, false, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse69_subset r hr


end ProofLab.Erdos1011N41
