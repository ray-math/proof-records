import ProofLab.Erdos1011N41S10A5L9R471J85T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse3)
    (cert := [(10, true, 8), (16, true, 2), (18, true, 2), (20, true, 2), (23, true, 2), (28, true, 2), (31, true, 2), (33, true, 14), (39, true, 4), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (61, true, 2), (63, true, 4), (66, true, 2), (69, true, 1), (76, false, 14)])
    (bcert := [(697, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 4), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 7), (9, true, 10), (10, true, 2), (11, true, 8), (12, true, 20), (13, true, 10), (14, true, 10), (15, true, 20), (17, true, 10), (19, true, 6), (21, true, 10), (22, true, 17), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (29, true, 6), (30, true, 10), (32, true, 6), (34, true, 4), (35, true, 10), (36, true, 6), (37, true, 3), (38, true, 17), (40, true, 4), (41, true, 2), (42, true, 4), (43, true, 2), (44, true, 6), (45, true, 4), (46, true, 2), (47, true, 8), (48, true, 8), (49, true, 27), (51, true, 10), (53, true, 10), (54, true, 3), (56, true, 17), (59, true, 10), (60, true, 10), (62, true, 10), (63, true, 3), (64, true, 7), (65, true, 10), (67, true, 1), (68, true, 4), (70, true, 10), (71, true, 10), (72, true, 4), (73, true, 10), (75, true, 10), (76, true, 14), (77, false, 10), (78, false, 27), (79, false, 10), (80, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
