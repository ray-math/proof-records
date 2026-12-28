import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse9)
    (cert := [(31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (100, false, 1), (103, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse9_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse9)
    (cert := [(0, true, 108), (1, true, 108), (2, true, 88), (3, true, 108), (4, true, 108), (5, true, 88), (6, true, 88), (7, true, 88), (8, true, 88), (9, true, 14), (10, true, 88), (11, true, 2), (12, true, 20), (13, true, 45), (14, true, 45), (15, true, 90), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 45), (21, true, 20), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 20), (35, true, 752), (36, true, 90), (37, true, 20), (38, true, 43), (39, true, 2), (40, true, 20), (41, true, 20), (42, true, 45), (43, true, 20), (44, true, 135), (45, true, 45), (46, true, 45), (47, true, 18), (48, true, 108), (49, true, 9), (50, true, 90), (51, true, 8), (52, true, 82), (53, true, 22), (54, true, 68), (55, true, 90), (56, true, 88), (57, true, 2), (58, true, 18), (59, true, 72), (60, true, 180), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 14), (69, true, 6), (70, true, 45), (71, true, 45), (72, true, 63), (73, true, 18), (74, true, 54), (75, true, 108), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 108), (81, true, 108), (82, true, 216), (83, true, 20), (84, true, 20), (85, true, 14), (86, true, 6), (87, true, 8), (88, true, 10), (89, true, 2), (90, true, 20), (91, true, 45), (92, true, 108), (93, true, 108), (94, true, 108), (95, true, 18), (96, true, 88), (97, true, 20), (98, false, 20), (99, false, 20), (101, true, 432), (103, false, 752), (104, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse9_subset r hr


end ProofLab.Erdos1011N41
