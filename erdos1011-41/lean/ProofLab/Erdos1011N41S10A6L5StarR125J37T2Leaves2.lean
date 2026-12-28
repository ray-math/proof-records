import ProofLab.Erdos1011N41S10A6L5StarR125J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t2_sparse2)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 32), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 182), (9, true, 10), (10, true, 42), (15, true, 42), (16, true, 84), (17, true, 42), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 14), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 84), (31, true, 14), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 42), (36, true, 32), (37, true, 32), (38, true, 32), (39, true, 42), (40, true, 22), (41, true, 32), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 42), (46, true, 28), (47, true, 28), (48, true, 5), (49, true, 107), (50, true, 42), (51, true, 10), (52, true, 42), (53, false, 42), (59, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t2_sparse2)
    (cert := [(11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (56, false, 1), (58, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
