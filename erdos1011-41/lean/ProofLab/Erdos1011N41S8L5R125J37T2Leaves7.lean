import ProofLab.Erdos1011N41S8L5R125J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse7)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 3), (6, true, 6), (7, true, 6), (10, true, 6), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 6), (15, true, 10), (16, true, 9), (17, true, 6), (18, true, 3), (20, true, 9), (21, true, 10), (22, true, 7), (23, true, 2), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 16), (29, true, 1), (30, true, 8), (31, true, 6), (36, true, 4), (37, true, 3), (38, true, 3), (39, true, 6), (40, true, 6), (41, true, 6), (42, false, 9), (43, false, 6), (44, false, 10), (46, true, 6), (47, true, 7), (48, true, 12), (49, false, 6), (50, true, 13), (51, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse7)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 13), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 6), (21, true, 4), (22, true, 2), (23, true, 4), (24, true, 4), (25, true, 4), (28, true, 2), (29, true, 1), (30, true, 5), (32, true, 11), (33, true, 13), (34, true, 13), (35, true, 11), (37, true, 2), (38, true, 2), (39, true, 4), (40, true, 4), (41, true, 4), (42, false, 2), (43, false, 15), (44, false, 4), (45, true, 4), (46, true, 4), (47, true, 2), (49, true, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
