import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 49), (6, true, 14), (7, true, 14), (8, true, 94), (9, true, 41), (14, true, 8), (15, true, 7), (16, true, 6), (19, true, 6), (20, true, 7), (22, true, 14), (23, true, 14), (24, true, 30), (25, true, 24), (26, true, 3), (27, true, 24), (28, true, 14), (29, true, 6), (30, true, 27), (32, true, 6), (33, true, 1), (34, true, 6), (36, true, 6), (38, true, 4), (39, true, 2), (40, true, 6), (42, true, 7), (44, true, 2), (45, true, 4), (46, true, 6), (48, true, 4), (49, true, 2), (51, true, 6), (53, true, 7), (55, true, 6), (56, true, 6), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 6), (63, true, 2), (64, true, 5), (66, true, 6), (67, true, 6), (68, true, 6), (71, true, 6), (72, true, 1), (73, true, 6), (76, true, 6), (78, true, 2), (79, true, 3), (80, true, 2), (81, true, 6), (82, true, 6), (84, true, 3), (85, true, 1), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 49), (98, true, 8), (99, true, 8), (100, true, 8), (101, false, 94), (102, false, 41)])
    (bcert := [(102, false, 7), (108, false, 7), (116, false, 7), (612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (4, true, 8), (6, true, 14), (7, true, 14), (8, true, 43), (10, true, 8), (11, true, 43), (12, true, 35), (13, true, 8), (15, true, 7), (16, true, 6), (17, true, 4), (18, true, 2), (21, true, 7), (22, true, 14), (23, true, 14), (24, true, 30), (25, true, 24), (26, true, 3), (27, true, 24), (28, true, 14), (29, true, 6), (30, true, 27), (31, true, 7), (34, true, 4), (35, true, 2), (37, true, 6), (38, true, 6), (41, true, 6), (43, true, 7), (44, true, 4), (45, true, 2), (46, true, 6), (47, true, 2), (48, true, 2), (50, true, 2), (52, true, 6), (54, true, 7), (55, true, 6), (56, true, 6), (58, true, 6), (60, true, 6), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 3), (66, true, 6), (67, true, 6), (68, true, 4), (69, true, 2), (70, true, 6), (73, true, 2), (74, true, 5), (75, true, 6), (77, true, 1), (78, true, 6), (81, true, 6), (83, true, 6), (84, true, 3), (85, true, 1), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 43), (99, true, 8), (100, true, 8), (101, false, 43), (102, true, 51), (103, false, 35)])
    (bcert := [(102, false, 7), (108, false, 7), (116, false, 7), (612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
