import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse19)
    (cert := [(1, true, 24), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 24), (7, true, 6), (10, true, 30), (12, true, 30), (13, true, 10), (15, true, 10), (16, true, 20), (18, true, 10), (21, true, 10), (22, true, 6), (25, true, 20), (26, true, 10), (28, true, 10), (29, true, 20), (43, true, 20), (47, true, 20), (49, true, 20), (51, true, 30), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 30), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 20), (65, true, 10), (66, true, 10), (70, true, 20), (71, true, 6), (73, true, 20), (75, true, 10), (76, true, 20), (77, true, 6), (79, true, 20), (81, true, 20), (83, true, 10), (85, true, 30), (86, true, 10), (87, true, 10), (88, true, 6), (90, true, 6), (92, true, 6), (93, true, 4), (95, true, 5), (96, true, 30), (97, true, 6), (98, true, 30), (99, false, 6), (100, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse19)
    (cert := [(0, true, 6), (2, true, 5), (3, true, 6), (4, true, 6), (6, true, 5), (8, true, 1), (9, true, 6), (11, true, 6), (12, true, 6), (14, true, 4), (17, true, 4), (19, true, 2), (20, true, 2), (23, true, 1), (24, true, 4), (27, true, 4), (30, true, 4), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (44, true, 2), (45, true, 2), (46, true, 4), (48, true, 2), (50, true, 2), (58, true, 1), (64, true, 4), (67, true, 2), (68, true, 2), (69, true, 4), (72, true, 1), (73, true, 6), (74, true, 2), (75, true, 2), (78, true, 1), (79, true, 2), (80, true, 6), (82, true, 2), (84, true, 4), (86, true, 4), (87, true, 2), (89, true, 1), (91, true, 1), (92, true, 1), (94, true, 2), (96, true, 6), (97, true, 1), (99, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse19_subset r hr


end ProofLab.Erdos1011N41
