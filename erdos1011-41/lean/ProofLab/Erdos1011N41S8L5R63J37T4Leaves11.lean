import ProofLab.Erdos1011N41S8L5R63J37T4Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse11)
    (cert := [(0, true, 18), (1, true, 8), (2, true, 12), (4, true, 32), (5, true, 4), (6, true, 32), (8, true, 28), (9, true, 2), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 2), (16, true, 2), (17, true, 30), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 10), (24, true, 30), (26, true, 10), (28, true, 10), (29, true, 2), (30, true, 134), (32, true, 2), (34, true, 30), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (41, true, 12), (42, true, 32), (43, true, 32), (45, true, 20), (46, true, 20), (47, true, 30), (48, true, 20), (49, true, 20), (51, true, 20), (53, true, 20), (54, true, 20), (56, true, 22), (58, true, 30), (59, true, 2), (61, true, 30), (64, true, 60), (66, true, 2), (67, true, 12), (68, true, 2), (70, true, 2), (71, true, 10), (72, true, 10), (75, true, 5), (76, true, 22), (77, true, 32), (78, true, 30), (80, true, 2), (81, true, 12), (82, true, 64), (83, true, 30), (85, false, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse11)
    (cert := [(0, true, 36), (3, true, 8), (4, true, 36), (6, true, 32), (7, true, 16), (8, true, 32), (10, true, 4), (11, true, 16), (12, true, 16), (13, true, 4), (14, true, 16), (16, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 16), (24, true, 29), (25, true, 64), (27, true, 4), (28, true, 16), (31, true, 32), (32, true, 4), (33, true, 3), (35, true, 4), (37, true, 4), (39, true, 4), (40, true, 4), (41, true, 12), (42, true, 32), (43, true, 32), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 3), (49, true, 48), (50, true, 4), (52, true, 32), (53, true, 20), (54, true, 20), (55, true, 8), (56, true, 32), (57, true, 3), (59, true, 4), (60, true, 3), (62, true, 13), (63, true, 22), (65, true, 4), (67, true, 4), (69, true, 4), (70, true, 4), (73, true, 3), (74, true, 13), (76, true, 36), (77, true, 36), (78, true, 24), (79, true, 4), (81, true, 12), (82, true, 64), (83, true, 29), (85, true, 32), (87, false, 3), (90, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
