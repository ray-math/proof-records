import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse20)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (21, true, 2), (23, true, 2), (24, true, 6), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 4), (38, true, 4), (43, true, 2), (44, true, 2), (47, true, 2), (48, true, 2), (50, true, 6), (51, true, 2), (52, true, 4), (53, true, 6), (54, true, 2), (55, true, 2), (60, true, 2), (63, true, 4), (69, true, 4), (70, true, 2), (73, true, 4), (74, true, 2), (77, true, 2), (81, true, 2), (85, true, 2), (89, true, 2), (90, true, 1), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 8), (100, false, 4), (101, true, 2), (102, false, 4), (103, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse20)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 4), (13, true, 4), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 18), (23, true, 14), (24, true, 154), (25, true, 4), (26, true, 7), (28, true, 7), (30, true, 7), (32, true, 14), (33, true, 14), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 147), (38, true, 140), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 18), (45, true, 7), (46, true, 7), (49, true, 7), (55, true, 14), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 2), (61, true, 10), (62, true, 6), (64, true, 14), (65, true, 7), (66, true, 4), (67, true, 7), (68, true, 14), (71, true, 14), (72, true, 7), (75, true, 4), (76, true, 4), (78, true, 18), (79, true, 4), (80, true, 4), (81, true, 2), (82, true, 6), (83, true, 10), (84, true, 4), (86, true, 18), (87, true, 4), (88, true, 14), (91, true, 4), (92, true, 3), (93, true, 14), (94, true, 14), (97, true, 14), (98, true, 168), (100, false, 140), (101, true, 14), (102, true, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
