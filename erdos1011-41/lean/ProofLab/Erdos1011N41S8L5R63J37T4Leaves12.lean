import ProofLab.Erdos1011N41S8L5R63J37T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse12)
    (cert := [(0, true, 22), (1, true, 20), (2, true, 44), (3, true, 16), (4, true, 8), (5, true, 44), (6, true, 36), (7, true, 2), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 14), (20, true, 182), (21, true, 14), (22, true, 14), (23, true, 2), (24, true, 2), (25, true, 42), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 156), (31, true, 44), (32, true, 44), (33, true, 28), (34, true, 28), (35, true, 140), (38, true, 42), (39, true, 28), (40, true, 28), (41, true, 28), (42, true, 28), (43, true, 28), (44, true, 30), (45, true, 42), (46, true, 2), (47, true, 42), (49, true, 84), (51, true, 2), (53, true, 16), (54, true, 2), (55, true, 2), (56, true, 14), (58, true, 14), (59, true, 7), (60, true, 42), (61, true, 28), (62, true, 42), (63, true, 2), (64, true, 156), (65, true, 88), (66, true, 182), (70, false, 42), (74, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 4 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t4_sparse12)
    (cert := [(0, true, 18), (1, true, 12), (2, true, 32), (3, true, 8), (4, true, 4), (5, true, 32), (6, true, 28), (7, true, 2), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 2), (12, true, 2), (13, true, 104), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 10), (21, true, 10), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 30), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 12), (31, true, 32), (32, true, 32), (33, true, 20), (34, true, 20), (36, true, 104), (37, true, 30), (38, true, 30), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 22), (45, true, 30), (46, true, 2), (48, true, 30), (50, true, 60), (52, true, 2), (53, true, 12), (54, true, 2), (55, true, 2), (57, true, 10), (58, true, 10), (59, true, 5), (60, true, 30), (61, true, 128), (62, true, 30), (63, true, 2), (64, true, 12), (65, true, 64), (69, false, 104), (70, false, 30), (74, true, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t4_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
