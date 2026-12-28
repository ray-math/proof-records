import ProofLab.Erdos1011N41S8L5R111J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse2)
    (cert := [(2, true, 3), (3, true, 3), (4, true, 4), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 5), (10, true, 3), (11, true, 3), (12, true, 8), (13, true, 3), (14, true, 4), (15, true, 3), (16, true, 4), (17, true, 1), (18, true, 11), (19, true, 1), (20, true, 13), (22, true, 8), (23, true, 8), (24, true, 4), (25, true, 11), (26, true, 2), (27, true, 10), (28, true, 8), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 3), (34, true, 3), (35, true, 3), (36, false, 8), (37, true, 3), (38, true, 3), (39, false, 1), (40, false, 11), (41, false, 13)])
    (bcert := [(118, false, 1), (180, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse2)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 6), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 8), (19, true, 1), (21, true, 3), (22, true, 3), (24, true, 3), (25, true, 8), (26, true, 1), (27, true, 8), (28, true, 5), (29, true, 1), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, false, 6), (38, true, 3), (40, false, 8), (42, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
