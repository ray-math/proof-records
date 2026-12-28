import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 5), (9, true, 5), (10, true, 6), (11, true, 6), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 6), (16, true, 6), (17, true, 48), (18, true, 6), (19, true, 6), (20, true, 5), (21, true, 1), (22, true, 1), (23, true, 3), (24, true, 17), (25, true, 1), (26, true, 4), (27, true, 1), (28, true, 6), (29, true, 10), (30, true, 42), (34, true, 12), (35, true, 12), (36, true, 24), (37, true, 5), (38, true, 1), (39, true, 6), (40, true, 1), (41, true, 9), (42, true, 5), (43, true, 1), (44, true, 6), (45, true, 6), (48, false, 12), (50, false, 42), (51, false, 12), (52, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse2)
    (cert := [(30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (50, false, 1), (51, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
