import ProofLab.Erdos1011N41S8L5R47J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t3_sparse3)
    (cert := [(0, true, 55), (1, true, 55), (6, true, 55), (7, true, 55), (8, true, 44), (9, true, 55), (10, true, 11), (11, true, 11), (12, true, 55), (14, true, 4), (19, true, 4), (21, true, 55), (22, true, 55), (23, true, 22), (24, true, 44), (27, true, 4), (28, true, 4), (30, true, 11), (31, true, 55), (32, true, 4), (34, true, 11), (35, true, 55), (37, true, 22), (38, true, 55), (39, true, 55), (40, true, 4), (43, true, 4), (45, true, 4), (46, true, 51), (48, true, 7), (49, true, 12), (51, true, 4), (54, true, 23), (55, true, 47), (57, true, 4), (58, true, 29), (59, true, 55), (60, true, 55), (62, true, 55), (63, true, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 3 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t3_sparse3)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 10), (4, true, 8), (5, true, 8), (6, true, 10), (7, true, 10), (11, true, 10), (13, true, 8), (15, true, 10), (16, true, 10), (17, true, 20), (18, true, 10), (20, true, 50), (25, true, 10), (26, true, 8), (28, true, 8), (29, true, 8), (31, true, 2), (33, true, 8), (35, true, 2), (36, true, 8), (38, true, 20), (40, true, 2), (41, true, 6), (42, true, 8), (44, true, 8), (47, true, 18), (50, true, 8), (52, true, 4), (53, true, 12), (55, true, 2), (56, true, 3), (57, true, 2), (59, true, 10), (60, true, 10), (61, true, 40), (62, false, 10), (63, false, 8), (64, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
