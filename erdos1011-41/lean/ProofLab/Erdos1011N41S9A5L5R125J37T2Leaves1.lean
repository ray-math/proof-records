import ProofLab.Erdos1011N41S9A5L5R125J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(406, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(406, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse1)
    (cert := [(0, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (13, false, 1), (15, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(406, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 2 ++ [⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(488, (1 : Int))], some (1 : Int), none⟩, ⟨[(489, (1 : Int))], some (1 : Int), none⟩, ⟨[(504, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(406, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t2_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (13, false, 1), (14, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
