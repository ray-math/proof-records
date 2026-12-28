import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse70

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse70)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 4), (18, true, 10), (20, true, 10), (22, true, 10), (23, true, 10), (25, true, 10), (27, true, 6), (28, true, 144), (29, true, 10), (31, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (39, true, 6), (40, true, 10), (41, true, 144), (42, true, 134), (43, true, 20), (46, true, 6), (48, true, 10), (49, true, 20), (51, true, 10), (53, true, 10), (55, true, 20), (57, true, 10), (59, true, 6), (61, true, 6), (62, true, 4), (64, true, 2), (66, true, 4), (68, true, 2), (69, true, 1), (70, true, 4), (71, true, 10), (72, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (78, true, 20), (81, true, 144), (82, true, 144), (83, false, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse70_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse70)
    (cert := [(2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (10, true, 6), (11, true, 6), (12, true, 1), (15, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (24, true, 6), (26, true, 6), (27, true, 5), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 30), (33, true, 6), (36, true, 6), (37, true, 1), (38, true, 1), (39, true, 3), (41, true, 12), (43, true, 6), (44, true, 6), (45, true, 5), (47, true, 30), (50, true, 12), (52, true, 6), (54, true, 6), (56, true, 12), (58, true, 6), (60, true, 5), (61, true, 5), (63, true, 5), (65, true, 1), (67, true, 1), (68, true, 3), (69, true, 2), (70, true, 1), (71, true, 6), (73, true, 5), (74, true, 6), (75, true, 6), (76, true, 42), (81, true, 6), (82, true, 6), (84, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse70_subset r hr


end ProofLab.Erdos1011N41
