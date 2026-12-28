import ProofLab.Erdos1011N41S10A5L9R471J85T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse5)
    (cert := [(0, true, 10), (1, true, 2), (3, true, 10), (5, true, 10), (6, true, 8), (8, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 6), (15, true, 6), (18, true, 4), (20, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 4), (26, true, 10), (27, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 2), (34, true, 2), (36, true, 10), (37, true, 4), (40, true, 4), (43, true, 20), (45, true, 4), (46, true, 4), (48, true, 4), (50, true, 4), (52, true, 4), (54, true, 10), (55, true, 30), (60, true, 10), (61, true, 10), (63, true, 20), (66, true, 10), (67, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 4), (73, true, 1), (74, true, 10), (77, true, 10), (79, true, 10), (81, false, 10), (82, false, 30), (83, true, 10), (84, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse5)
    (cert := [(0, true, 2), (2, true, 1), (4, true, 2), (6, true, 14), (7, true, 1), (9, true, 2), (11, true, 2), (13, true, 2), (16, true, 2), (17, true, 14), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 14), (23, true, 2), (24, true, 2), (25, true, 1), (26, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (33, true, 1), (35, true, 2), (37, true, 1), (38, true, 10), (39, true, 14), (41, true, 1), (42, true, 4), (44, true, 1), (47, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (56, true, 14), (57, true, 12), (58, true, 12), (59, true, 2), (61, true, 2), (62, true, 4), (64, true, 12), (65, true, 2), (68, true, 2), (69, true, 4), (71, true, 2), (72, true, 1), (74, true, 2), (75, true, 2), (76, true, 1), (77, true, 2), (79, true, 2), (80, true, 24), (81, false, 14), (82, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
