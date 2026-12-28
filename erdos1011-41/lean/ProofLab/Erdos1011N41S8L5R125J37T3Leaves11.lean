import ProofLab.Erdos1011N41S8L5R125J37T3Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse11)
    (cert := [(0, true, 8), (3, true, 8), (4, true, 2), (5, true, 2), (6, true, 8), (7, true, 4), (9, true, 8), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 8), (16, true, 2), (18, true, 8), (19, true, 8), (20, true, 26), (23, true, 8), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 6), (29, true, 2), (30, true, 6), (31, true, 6), (32, true, 8), (34, true, 8), (35, true, 8), (36, true, 18), (38, true, 2), (39, true, 4), (40, true, 2), (41, true, 6), (42, true, 4), (44, true, 4), (45, true, 8), (46, true, 2), (47, true, 2), (48, true, 3), (51, true, 8), (56, true, 16), (57, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse11)
    (cert := [(1, true, 4), (2, true, 6), (3, true, 6), (6, true, 11), (7, true, 9), (8, true, 1), (9, true, 12), (10, true, 3), (12, true, 4), (13, true, 4), (14, true, 6), (16, true, 4), (17, true, 12), (18, true, 12), (21, true, 12), (22, true, 18), (24, true, 6), (25, true, 4), (26, true, 8), (27, true, 8), (29, true, 4), (30, true, 8), (31, true, 8), (33, true, 6), (34, true, 6), (35, true, 6), (37, true, 18), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 2), (47, true, 4), (49, true, 2), (50, true, 12), (51, true, 12), (52, true, 6), (54, true, 12), (56, true, 12), (57, true, 12), (58, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
