import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse16)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (9, true, 15), (10, true, 15), (11, true, 45), (14, true, 4), (15, true, 4), (17, true, 4), (18, true, 15), (19, true, 15), (20, true, 15), (21, true, 15), (23, true, 4), (25, true, 4), (26, true, 4), (29, true, 4), (30, true, 4), (32, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (39, true, 15), (40, true, 15), (41, true, 2), (42, true, 10), (43, true, 15), (44, true, 7), (45, true, 60), (47, true, 15), (48, true, 15), (49, true, 3), (50, true, 11), (51, true, 5), (52, true, 15), (54, true, 15), (55, true, 3), (56, true, 15), (57, true, 11), (58, true, 9), (59, true, 11), (60, true, 60), (62, true, 15), (63, true, 15), (64, true, 15), (65, true, 15), (67, true, 4), (68, true, 26), (69, true, 15), (72, false, 60), (73, false, 60), (74, false, 60), (75, true, 15), (76, true, 15), (77, true, 15), (78, true, 15), (79, true, 15), (80, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse16)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (38, true, 2), (39, true, 4), (46, true, 2), (48, true, 2), (53, true, 2), (56, true, 2), (57, true, 2), (61, true, 2), (62, true, 2), (66, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (72, false, 2), (73, false, 2), (74, false, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse16_subset r hr


end ProofLab.Erdos1011N41
