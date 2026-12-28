import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse4)
    (cert := [(1, true, 8), (2, true, 8), (3, true, 8), (7, true, 8), (8, true, 8), (10, true, 98), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 6), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 2), (20, true, 4), (21, true, 8), (22, true, 2), (23, true, 4), (25, true, 1), (31, true, 8), (32, true, 188), (33, true, 90), (34, true, 14), (35, true, 90), (36, true, 14), (38, true, 1), (39, true, 8), (40, true, 92), (42, true, 1), (43, true, 6), (44, true, 8), (45, true, 6), (46, true, 8), (48, true, 1), (49, true, 8), (50, true, 6), (51, true, 28), (53, true, 28), (55, true, 14), (57, true, 1), (58, true, 1), (60, true, 1), (63, true, 1), (64, true, 6), (66, true, 2), (67, true, 7), (68, true, 1), (70, true, 1), (72, true, 7), (74, true, 1), (75, true, 7), (76, true, 1), (77, true, 6), (78, true, 8), (79, true, 8), (81, true, 8), (82, false, 90), (83, false, 90), (85, true, 100), (86, true, 8), (87, false, 1), (88, true, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse4)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (13, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (19, true, 12), (21, true, 12), (24, true, 5), (26, true, 48), (27, true, 12), (28, true, 12), (29, true, 12), (30, true, 12), (31, true, 12), (34, true, 12), (35, true, 48), (36, true, 12), (37, true, 3), (38, true, 2), (39, true, 12), (40, true, 12), (41, true, 5), (44, true, 12), (46, true, 12), (47, true, 5), (49, true, 12), (51, true, 24), (52, true, 12), (53, true, 12), (54, true, 12), (56, true, 5), (59, true, 5), (61, true, 5), (62, true, 5), (64, true, 7), (65, true, 10), (69, true, 5), (71, true, 5), (73, true, 17), (76, true, 5), (77, true, 1), (80, true, 12), (81, true, 12), (83, false, 48), (85, true, 24), (86, true, 12), (87, true, 91)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
