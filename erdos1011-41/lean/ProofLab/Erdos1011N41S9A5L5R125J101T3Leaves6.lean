import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse6)
    (cert := [(19, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (73, false, 1), (74, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse6)
    (cert := [(0, true, 400), (1, true, 400), (2, true, 400), (3, true, 400), (4, true, 400), (5, true, 16), (6, true, 350), (7, true, 350), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 32), (14, true, 384), (15, true, 350), (16, true, 100), (17, true, 200), (18, true, 50), (20, true, 400), (21, true, 400), (22, true, 16), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 16), (30, true, 112), (31, true, 304), (32, true, 16), (33, true, 50), (34, true, 50), (35, true, 250), (36, true, 400), (37, true, 200), (38, true, 150), (39, true, 350), (40, true, 300), (41, true, 50), (42, true, 400), (43, true, 16), (44, true, 16), (45, true, 16), (46, true, 384), (47, true, 32), (48, true, 16), (49, true, 16), (50, true, 16), (51, true, 384), (52, true, 32), (53, true, 16), (54, true, 336), (55, true, 80), (56, true, 352), (57, true, 64), (58, true, 176), (59, true, 240), (60, true, 8), (61, true, 167), (62, true, 25), (63, true, 400), (64, true, 400), (65, true, 400), (66, true, 384), (67, true, 400), (73, true, 800)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
