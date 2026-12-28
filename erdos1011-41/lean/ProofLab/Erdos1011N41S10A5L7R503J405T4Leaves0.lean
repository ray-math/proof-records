import ProofLab.Erdos1011N41S10A5L7R503J405T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 4), (3, true, 4), (5, true, 4), (7, true, 1), (8, true, 1), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (16, true, 2), (17, true, 2), (18, true, 2), (22, true, 4), (24, true, 1), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (31, true, 4), (32, true, 2), (35, true, 4), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 4), (44, true, 4), (47, true, 4), (48, true, 4), (50, true, 4), (53, true, 4), (56, true, 4), (57, true, 4), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 4), (65, true, 4), (67, true, 5), (68, true, 4), (71, false, 1), (75, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 4 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t4_sparse0)
    (cert := [(0, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (9, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 15), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 5), (23, true, 5), (25, true, 80), (26, true, 10), (27, true, 6), (28, true, 24), (29, true, 10), (30, true, 11), (32, true, 19), (33, true, 24), (34, true, 7), (35, true, 29), (36, true, 8), (37, true, 10), (40, true, 30), (42, true, 5), (43, true, 11), (44, true, 10), (45, true, 4), (46, true, 20), (48, true, 20), (49, true, 20), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 20), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 10), (64, true, 5), (66, true, 5), (67, true, 5), (76, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
