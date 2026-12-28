import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse18)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 4), (6, true, 10), (7, true, 10), (8, true, 6), (9, true, 10), (10, true, 8), (11, true, 2), (12, true, 4), (14, true, 2), (15, true, 6), (17, true, 6), (19, true, 10), (21, true, 6), (22, true, 6), (25, true, 4), (26, true, 2), (28, true, 2), (29, true, 4), (32, true, 6), (33, true, 4), (34, true, 2), (37, true, 6), (40, true, 4), (41, true, 2), (42, true, 6), (60, true, 8), (62, true, 8), (65, true, 10), (67, true, 4), (68, true, 4), (71, true, 8), (74, true, 8), (77, true, 8), (79, true, 10), (82, true, 2), (83, true, 8), (84, true, 1), (86, true, 4), (87, true, 10), (88, false, 10), (89, false, 10), (90, false, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse18)
    (cert := [(1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (6, true, 40), (9, true, 40), (13, true, 32), (15, true, 32), (16, true, 32), (18, true, 30), (20, true, 32), (23, true, 32), (24, true, 8), (25, true, 24), (27, true, 32), (30, true, 24), (31, true, 8), (34, true, 32), (35, true, 24), (36, true, 8), (38, true, 24), (39, true, 8), (43, true, 24), (44, true, 8), (45, true, 40), (46, true, 40), (47, true, 40), (48, true, 40), (49, true, 40), (50, true, 40), (51, true, 40), (52, true, 40), (53, true, 40), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 8), (58, true, 16), (59, true, 40), (61, true, 8), (63, true, 10), (64, true, 20), (66, true, 16), (67, true, 16), (69, true, 32), (70, true, 8), (72, true, 16), (73, true, 16), (75, true, 8), (76, true, 32), (78, true, 30), (80, true, 20), (81, true, 10), (84, true, 7), (85, true, 5), (86, true, 8), (87, true, 40), (88, false, 30), (89, false, 30), (90, true, 450)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse18_subset r hr


end ProofLab.Erdos1011N41
