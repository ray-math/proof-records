import ProofLab.Erdos1011N41S8L5R125J37T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse16)
    (cert := [(0, true, 24), (2, true, 4), (3, true, 6), (4, true, 4), (5, true, 20), (6, true, 22), (7, true, 24), (8, true, 24), (9, true, 14), (10, true, 2), (11, true, 2), (12, true, 12), (13, true, 24), (14, true, 2), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 166), (20, true, 36), (22, true, 2), (23, true, 18), (24, true, 22), (25, true, 2), (26, true, 18), (28, true, 22), (29, true, 36), (31, true, 24), (32, true, 12), (33, true, 24), (34, true, 12), (35, true, 74), (38, true, 2), (39, true, 18), (40, true, 22), (41, true, 4), (42, true, 4), (45, true, 38), (46, true, 2), (48, true, 17), (50, true, 12), (52, true, 20), (53, true, 48), (54, true, 24), (56, false, 166)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse16)
    (cert := [(0, true, 44), (1, true, 33), (2, true, 2), (4, true, 26), (5, true, 18), (6, true, 31), (7, true, 44), (8, true, 44), (10, true, 13), (11, true, 13), (13, true, 11), (14, true, 13), (15, true, 44), (16, true, 44), (17, true, 44), (19, true, 44), (21, true, 11), (22, true, 13), (23, true, 26), (24, true, 31), (25, true, 13), (26, true, 8), (27, true, 18), (28, true, 31), (30, true, 11), (31, true, 11), (33, true, 11), (36, true, 22), (37, true, 33), (38, true, 13), (39, true, 29), (40, true, 28), (41, true, 26), (42, true, 23), (43, true, 3), (44, true, 24), (46, true, 11), (47, true, 2), (49, true, 9), (50, true, 11), (51, true, 33), (52, true, 18), (53, true, 88), (54, true, 44), (56, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
