import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse10)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (11, true, 10), (13, true, 11), (15, true, 11), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 8), (20, true, 2), (21, true, 2), (22, true, 8), (23, true, 32), (28, true, 11), (29, true, 40), (31, true, 11), (33, true, 11), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 4), (38, true, 6), (39, true, 10), (40, true, 32), (42, true, 11), (43, true, 10), (45, true, 11), (46, true, 11), (47, true, 22), (49, true, 11), (52, true, 22), (53, true, 11), (54, true, 10), (55, true, 4), (56, true, 6), (57, true, 10), (58, true, 32), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 32), (65, true, 10), (66, true, 32), (70, true, 20), (71, true, 12), (72, true, 20), (73, true, 12), (76, true, 11), (78, true, 22), (79, true, 11), (86, true, 10), (87, true, 1), (88, true, 22), (89, true, 22), (90, true, 12), (91, true, 22), (93, true, 22), (94, false, 40), (95, true, 22), (96, false, 166), (97, true, 22), (98, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse10)
    (cert := [(1, true, 9), (2, true, 9), (4, true, 9), (6, true, 9), (7, true, 9), (8, true, 9), (10, true, 15), (12, true, 24), (14, true, 24), (24, true, 6), (25, true, 9), (26, true, 9), (27, true, 19), (28, true, 5), (29, true, 87), (30, true, 5), (31, true, 19), (32, true, 24), (40, true, 24), (41, true, 24), (44, true, 10), (45, true, 14), (46, true, 29), (47, true, 19), (48, true, 9), (49, true, 9), (50, true, 6), (51, true, 48), (59, true, 24), (64, true, 24), (67, true, 24), (68, true, 9), (69, true, 9), (71, true, 6), (72, true, 3), (73, true, 9), (74, true, 9), (75, true, 3), (76, true, 24), (77, true, 10), (78, true, 29), (79, true, 9), (80, true, 20), (81, true, 5), (82, true, 10), (83, true, 29), (84, true, 24), (85, true, 12), (88, true, 9), (91, true, 9), (92, true, 9), (93, true, 9), (94, false, 87), (95, true, 9), (96, true, 9), (98, false, 111)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse10_subset r hr


end ProofLab.Erdos1011N41
