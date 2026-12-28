import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse2)
    (cert := [(0, true, 52), (1, true, 52), (2, true, 30), (3, true, 16), (4, true, 52), (6, true, 52), (8, true, 52), (9, true, 52), (10, true, 52), (11, true, 210), (12, true, 22), (14, true, 22), (17, true, 22), (18, true, 22), (20, true, 22), (22, true, 22), (23, true, 284), (25, true, 22), (27, true, 22), (28, true, 22), (30, true, 22), (32, true, 14), (33, true, 8), (34, true, 22), (36, true, 22), (38, true, 22), (40, true, 22), (42, true, 22), (44, true, 8), (45, true, 14), (46, true, 22), (47, true, 22), (50, true, 22), (51, true, 52), (52, true, 36), (53, true, 48), (54, true, 52), (55, true, 52), (56, true, 22), (57, true, 284), (60, true, 52), (61, true, 52), (62, true, 52), (63, true, 4), (64, true, 52), (65, true, 50), (66, true, 52), (67, true, 52), (68, true, 52), (69, true, 52), (70, true, 52), (71, true, 2), (72, true, 22), (73, true, 284), (75, true, 30), (76, true, 16), (77, true, 52), (78, true, 52), (79, true, 52), (80, true, 52), (81, true, 30), (82, true, 22), (83, true, 109), (84, true, 52), (85, true, 52), (86, false, 284), (87, false, 284), (88, false, 284), (90, false, 1124), (91, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse2)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 2), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (10, true, 26), (11, true, 112), (13, true, 10), (15, true, 10), (16, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (24, true, 148), (26, true, 10), (27, true, 10), (29, true, 10), (31, true, 10), (32, true, 4), (33, true, 6), (34, true, 6), (35, true, 4), (37, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (43, true, 10), (46, true, 10), (48, true, 10), (49, true, 26), (51, true, 26), (52, true, 24), (53, true, 10), (54, true, 26), (55, true, 26), (56, true, 10), (58, true, 148), (59, true, 26), (61, true, 26), (62, true, 26), (63, true, 16), (64, true, 26), (65, true, 18), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 26), (70, true, 26), (71, true, 8), (72, true, 10), (74, true, 148), (75, true, 16), (76, true, 12), (77, true, 26), (78, true, 26), (79, true, 26), (80, true, 26), (81, true, 16), (82, true, 10), (83, true, 59), (84, true, 26), (85, true, 26), (86, false, 148), (87, false, 148), (88, false, 148), (90, true, 26), (91, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
