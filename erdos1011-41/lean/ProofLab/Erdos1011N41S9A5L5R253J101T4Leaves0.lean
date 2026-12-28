import ProofLab.Erdos1011N41S9A5L5R253J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (9, true, 20), (10, true, 30), (11, true, 20), (12, true, 20), (13, true, 10), (15, true, 230), (16, true, 20), (17, true, 10), (18, true, 20), (19, true, 22), (20, true, 6), (21, true, 22), (23, true, 50), (25, true, 50), (29, true, 50), (31, true, 20), (32, true, 20), (34, true, 10), (35, true, 20), (36, true, 20), (37, true, 10), (38, true, 100), (40, true, 22), (41, true, 6), (42, true, 22), (45, true, 2), (46, true, 2), (47, true, 25), (48, true, 10), (49, true, 20), (51, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 6), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 4), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 2), (22, true, 42), (24, true, 8), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 8), (31, true, 2), (32, true, 2), (33, true, 4), (36, true, 8), (39, true, 16), (40, true, 4), (42, true, 4), (43, true, 2), (44, true, 2), (47, true, 4), (53, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
