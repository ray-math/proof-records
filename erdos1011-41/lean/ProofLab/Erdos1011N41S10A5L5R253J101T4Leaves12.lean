import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse12)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (7, true, 3), (9, true, 3), (11, true, 3), (13, true, 6), (15, true, 6), (23, true, 3), (24, true, 3), (25, true, 5), (26, true, 1), (27, true, 18), (28, true, 1), (29, true, 5), (31, true, 6), (38, true, 6), (39, true, 6), (43, true, 2), (44, true, 4), (45, true, 7), (46, true, 5), (48, true, 3), (49, true, 3), (50, true, 12), (56, true, 6), (60, true, 6), (62, true, 3), (63, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (71, true, 6), (72, true, 2), (74, true, 7), (75, true, 3), (76, true, 4), (77, true, 1), (78, true, 2), (79, true, 7), (80, true, 6), (81, true, 3), (84, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, false, 18), (91, true, 3), (92, true, 3), (93, true, 3), (94, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse12)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 4), (14, true, 5), (16, true, 5), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 6), (23, true, 2), (24, true, 6), (25, true, 5), (27, true, 70), (30, true, 5), (32, true, 5), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 14), (40, true, 5), (41, true, 4), (42, true, 5), (46, true, 5), (47, true, 10), (49, true, 5), (51, true, 10), (52, true, 5), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 14), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 14), (61, true, 4), (62, true, 14), (64, true, 8), (65, true, 6), (68, true, 10), (69, true, 2), (70, true, 2), (71, true, 5), (73, true, 5), (74, true, 10), (82, true, 4), (83, true, 1), (84, true, 6), (85, true, 10), (86, true, 10), (87, true, 10), (89, true, 10), (90, false, 70), (91, true, 10), (92, true, 10), (94, true, 10), (96, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse12_subset r hr


end ProofLab.Erdos1011N41
