import ProofLab.Erdos1011N41S10A5L7R501J149T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse7)
    (cert := [(0, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 6), (8, true, 3), (10, true, 6), (11, true, 3), (14, true, 3), (15, true, 6), (16, true, 3), (18, true, 6), (20, true, 3), (21, true, 6), (22, true, 6), (23, true, 12), (24, true, 6), (25, true, 6), (27, true, 12), (30, true, 6), (32, true, 4), (33, true, 6), (34, true, 2), (35, true, 6), (36, true, 6), (38, true, 12), (39, true, 2), (40, true, 10), (41, true, 2), (42, true, 10), (44, true, 54), (46, true, 12), (48, true, 12), (50, true, 24), (59, true, 6), (60, true, 6), (61, true, 12), (63, true, 4), (64, true, 8), (65, true, 2), (66, true, 8), (67, true, 14), (70, true, 8), (71, true, 14), (72, true, 6), (73, true, 12), (74, true, 6), (83, true, 12), (84, true, 6), (85, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t3_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t3_sparse7)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 1), (3, true, 3), (7, true, 2), (8, true, 1), (9, true, 4), (12, true, 1), (13, true, 4), (15, true, 4), (17, true, 2), (18, true, 4), (19, true, 4), (21, true, 4), (23, true, 2), (24, true, 2), (26, true, 4), (28, true, 2), (29, true, 4), (31, true, 4), (33, true, 2), (35, true, 4), (36, true, 4), (37, true, 2), (40, true, 2), (43, true, 4), (45, true, 2), (47, true, 2), (49, true, 2), (50, true, 4), (51, true, 16), (52, true, 4), (53, true, 4), (54, true, 2), (55, true, 2), (56, true, 4), (57, true, 4), (58, true, 4), (60, true, 8), (62, true, 2), (64, true, 2), (68, true, 4), (69, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 4), (83, true, 8), (86, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t3_sparse7_subset r hr


end ProofLab.Erdos1011N41
