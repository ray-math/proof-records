import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 4), (10, true, 2), (11, true, 4), (13, true, 22), (17, true, 6), (21, true, 3), (23, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 1), (35, true, 6), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 1), (40, true, 5), (42, true, 12), (44, true, 2), (45, true, 2), (46, true, 2), (48, true, 3), (49, true, 2), (50, true, 2), (52, false, 3), (53, false, 6), (55, true, 5), (56, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 1), (9, true, 1), (10, true, 2), (12, true, 1), (14, true, 8), (15, true, 1), (16, true, 1), (18, true, 2), (19, true, 1), (20, true, 6), (22, true, 1), (24, true, 1), (25, true, 2), (27, true, 1), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 8), (34, true, 2), (36, true, 2), (39, true, 2), (41, true, 4), (43, true, 1), (44, true, 1), (45, true, 2), (47, true, 1), (49, true, 2), (50, true, 2), (51, false, 6), (53, false, 2), (55, true, 12), (56, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
