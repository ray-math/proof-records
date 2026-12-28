import ProofLab.Erdos1011N41S8L5R125J37T3Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse12)
    (cert := [(1, true, 2), (2, true, 4), (3, true, 2), (4, true, 2), (6, true, 6), (7, true, 4), (8, true, 6), (9, true, 2), (11, true, 2), (12, true, 2), (15, true, 2), (16, true, 6), (19, true, 6), (21, true, 6), (22, true, 6), (24, true, 2), (25, true, 4), (26, true, 4), (28, true, 2), (29, true, 4), (30, true, 4), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 4), (44, true, 4), (45, true, 4), (46, true, 2), (50, true, 2), (52, true, 1), (53, true, 6), (54, true, 6), (55, true, 4), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse12)
    (cert := [(0, true, 8), (4, true, 16), (5, true, 14), (6, true, 16), (7, true, 2), (8, true, 16), (9, true, 12), (10, true, 10), (11, true, 2), (12, true, 2), (13, true, 8), (14, true, 16), (15, true, 2), (17, true, 16), (18, true, 16), (20, true, 94), (23, true, 24), (24, true, 2), (26, true, 14), (27, true, 14), (28, true, 2), (29, true, 14), (30, true, 14), (31, true, 24), (32, true, 16), (33, true, 8), (34, true, 16), (35, true, 8), (36, true, 50), (38, true, 2), (39, true, 14), (41, true, 14), (42, true, 2), (43, true, 2), (45, true, 4), (47, true, 12), (48, true, 14), (49, true, 2), (51, true, 11), (54, true, 16), (58, true, 32), (60, false, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
