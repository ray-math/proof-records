import ProofLab.Erdos1011N41S10A5L9R477J85T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse0)
    (cert := [(12, true, 2), (61, true, 10), (64, true, 2), (67, true, 2), (70, true, 4), (73, true, 2), (78, true, 1), (86, false, 2), (87, false, 10)])
    (bcert := [(142, false, 2), (262, false, 2), (622, false, 2), (652, false, 2), (654, false, 4), (697, false, 2), (742, false, 2), (772, false, 2), (774, false, 4), (782, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 4 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t4_sparse0)
    (cert := [(0, true, 28), (1, true, 8), (2, true, 8), (3, true, 28), (4, true, 4), (5, true, 4), (6, true, 20), (7, true, 8), (8, true, 8), (9, true, 28), (10, true, 16), (11, true, 24), (12, true, 72), (13, true, 54), (14, true, 26), (15, true, 28), (16, true, 4), (17, true, 105), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 28), (25, true, 2), (26, true, 24), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 53), (33, true, 28), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 24), (40, true, 24), (41, true, 24), (42, true, 24), (43, true, 4), (44, true, 28), (45, true, 22), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 24), (55, true, 24), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 12), (62, true, 28), (63, true, 54), (65, true, 4), (66, true, 54), (68, true, 75), (69, true, 75), (71, true, 4), (72, true, 12), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 6), (79, true, 42), (80, true, 20), (81, true, 28), (82, true, 24), (83, true, 24), (84, true, 4), (86, false, 159), (87, true, 28)])
    (bcert := [(652, false, 54), (654, false, 69), (742, false, 4), (772, false, 6), (774, false, 150)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
