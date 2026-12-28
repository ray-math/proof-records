import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse65

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf130 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(2060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(877, (1 : Int))], some (1 : Int), none⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(909, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(2060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(877, (1 : Int))], some (1 : Int), none⟩, ⟨[(901, (1 : Int))], some (1 : Int), none⟩, ⟨[(909, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse65)
    (cert := [(0, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (14, true, 1), (25, false, 1), (28, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse65_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf131 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(2060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(877, (1 : Int))], some (1 : Int), none⟩, ⟨[(901, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(2060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(781, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(877, (1 : Int))], some (1 : Int), none⟩, ⟨[(901, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse65)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (8, true, 1), (25, false, 1), (27, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse65_subset r hr


end ProofLab.Erdos1011N41
