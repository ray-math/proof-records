import ProofLab.Erdos1011N41S10A6L5StarR127J101T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse0)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 12), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 6), (20, true, 6), (21, true, 6), (23, true, 6), (24, true, 96), (27, true, 2), (29, true, 2), (30, true, 2), (33, true, 18), (34, true, 2), (37, true, 2), (38, true, 2), (41, true, 18), (42, true, 4), (43, true, 2), (44, true, 6), (45, true, 6), (47, true, 2), (48, true, 6), (49, true, 4), (50, true, 4), (51, true, 6), (53, true, 2), (54, true, 4), (55, true, 12), (57, true, 2), (58, true, 6), (59, true, 6), (60, true, 6), (62, true, 18), (64, true, 18), (69, true, 18), (70, true, 2), (71, true, 7), (72, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (81, false, 6), (83, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t8_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 8 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t8_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 60), (10, true, 24), (13, true, 24), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 12), (23, true, 24), (25, true, 420), (26, true, 396), (28, true, 5), (29, true, 5), (31, true, 5), (32, true, 84), (35, true, 5), (36, true, 5), (39, true, 5), (40, true, 84), (42, true, 24), (43, true, 24), (44, true, 14), (45, true, 16), (46, true, 11), (48, true, 24), (49, true, 14), (50, true, 19), (51, true, 8), (52, true, 24), (53, true, 19), (54, true, 24), (55, true, 43), (56, true, 3), (58, true, 84), (61, true, 84), (63, true, 84), (65, true, 12), (66, true, 24), (67, true, 24), (68, true, 24), (70, true, 5), (71, true, 37), (72, true, 24), (73, true, 396), (74, true, 24), (75, true, 24), (76, true, 24), (77, true, 24), (81, false, 24), (83, true, 420), (84, false, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
