import ProofLab.Erdos1011N41S10A6L5StarR127J97T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (10, true, 2), (12, true, 2), (13, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 40), (35, true, 6), (42, true, 6), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 6), (67, true, 6), (71, true, 12), (74, true, 3), (75, true, 2), (76, true, 2), (77, true, 2), (80, true, 4), (81, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t2_sparse4)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 12), (9, true, 61), (11, true, 72), (14, true, 42), (15, true, 12), (16, true, 30), (17, true, 42), (18, true, 42), (19, true, 22), (23, true, 72), (24, true, 72), (26, true, 72), (27, true, 30), (28, true, 12), (29, true, 6), (30, true, 36), (31, true, 42), (32, true, 30), (33, true, 12), (34, true, 22), (36, true, 42), (37, true, 42), (38, true, 30), (39, true, 12), (40, true, 42), (41, true, 22), (43, true, 30), (44, true, 72), (46, true, 24), (47, true, 54), (49, true, 72), (50, true, 30), (52, true, 48), (54, true, 48), (55, true, 72), (56, true, 30), (58, true, 12), (59, true, 12), (60, true, 22), (63, true, 22), (65, true, 11), (66, true, 11), (68, true, 6), (69, true, 72), (70, true, 28), (72, true, 22), (73, true, 20), (75, true, 72), (76, true, 72), (77, true, 72), (80, true, 144), (81, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
