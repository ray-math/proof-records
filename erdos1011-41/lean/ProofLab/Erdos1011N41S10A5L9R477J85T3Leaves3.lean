import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse3)
    (cert := [(2, true, 24), (4, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 36), (12, true, 24), (13, true, 48), (14, true, 36), (15, true, 5), (17, true, 24), (20, true, 24), (21, true, 12), (22, true, 5), (25, true, 5), (26, true, 24), (27, true, 288), (31, true, 5), (32, true, 60), (34, true, 24), (35, true, 12), (36, true, 24), (38, true, 5), (39, true, 11), (40, true, 6), (41, true, 24), (42, true, 24), (43, true, 60), (45, true, 60), (48, true, 24), (49, true, 24), (50, true, 12), (51, true, 24), (52, true, 12), (53, true, 24), (54, true, 120), (57, true, 5), (58, true, 5), (59, true, 3), (61, true, 24), (62, true, 19), (63, true, 19), (64, true, 5), (66, true, 5), (68, true, 14), (69, true, 8), (70, true, 19), (71, true, 24), (72, true, 5), (73, true, 25), (75, true, 24), (77, true, 24), (79, false, 24), (80, false, 288)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse3)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 5), (5, true, 11), (8, true, 11), (9, true, 11), (10, true, 11), (11, true, 22), (12, true, 11), (13, true, 22), (14, true, 11), (16, true, 5), (18, true, 11), (19, true, 11), (23, true, 5), (24, true, 4), (25, true, 1), (26, true, 11), (28, true, 11), (29, true, 99), (30, true, 5), (33, true, 22), (34, true, 11), (36, true, 11), (37, true, 5), (39, true, 4), (40, true, 11), (41, true, 1), (42, true, 11), (44, true, 22), (46, true, 11), (47, true, 11), (48, true, 11), (49, true, 11), (51, true, 22), (55, true, 44), (56, true, 5), (58, true, 5), (59, true, 3), (60, true, 1), (61, true, 11), (62, true, 6), (63, true, 6), (65, true, 5), (67, true, 5), (68, true, 10), (70, true, 11), (71, true, 6), (72, true, 5), (73, true, 6), (74, true, 11), (76, true, 11), (79, false, 11), (80, true, 11), (81, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
