import ProofLab.Erdos1011N41S10A6L5StarR125J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t2_sparse0)
    (cert := [(0, true, 36), (1, true, 10), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (8, true, 36), (9, true, 168), (10, true, 16), (11, true, 10), (12, true, 36), (17, true, 26), (18, true, 26), (19, true, 36), (20, true, 12), (21, true, 36), (22, true, 36), (23, true, 36), (24, true, 12), (25, true, 36), (26, true, 36), (27, true, 36), (28, true, 36), (29, true, 72), (30, true, 24), (31, true, 26), (32, true, 26), (33, true, 26), (34, true, 20), (35, true, 36), (36, true, 36), (37, true, 36), (38, true, 10), (39, true, 36), (40, true, 36), (41, true, 20), (42, true, 36), (43, true, 24), (44, true, 36), (45, true, 36), (46, true, 36), (47, true, 36), (48, true, 13), (49, true, 89), (50, true, 26), (51, true, 36), (52, false, 36), (61, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(777, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 37 2 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(760, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(777, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J37t2_sparse0)
    (cert := [(13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (54, false, 1), (61, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
