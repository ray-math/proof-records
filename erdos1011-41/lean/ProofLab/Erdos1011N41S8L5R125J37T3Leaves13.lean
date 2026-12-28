import ProofLab.Erdos1011N41S8L5R125J37T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse13)
    (cert := [(0, true, 6), (2, true, 2), (4, true, 8), (5, true, 2), (6, true, 8), (7, true, 4), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 30), (19, true, 8), (20, true, 2), (22, true, 8), (23, true, 4), (24, true, 2), (25, true, 6), (26, true, 6), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 18), (32, true, 2), (33, true, 6), (34, true, 6), (35, true, 2), (36, true, 2), (37, true, 4), (38, true, 6), (39, true, 4), (40, true, 2), (42, true, 3), (44, true, 6), (45, true, 8), (46, true, 8), (49, true, 16), (51, true, 8), (52, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse13)
    (cert := [(1, true, 6), (2, true, 6), (3, true, 2), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 6), (20, true, 2), (21, true, 2), (22, true, 6), (24, true, 2), (25, true, 4), (26, true, 4), (31, true, 6), (32, true, 2), (33, true, 4), (34, true, 4), (36, true, 4), (37, true, 4), (38, true, 2), (41, true, 2), (43, true, 1), (45, true, 6), (46, true, 6), (49, true, 12), (51, true, 6), (52, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
