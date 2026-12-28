import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse4)
    (cert := [(0, true, 34), (1, true, 34), (2, true, 34), (3, true, 34), (4, true, 52), (5, true, 52), (9, true, 34), (10, true, 178), (11, true, 144), (14, true, 34), (16, true, 26), (18, true, 18), (19, true, 2), (20, true, 16), (23, true, 26), (24, true, 52), (25, true, 52), (26, true, 105), (27, true, 87), (28, true, 9), (29, true, 87), (30, true, 52), (31, true, 18), (32, true, 96), (33, true, 26), (36, true, 18), (38, true, 18), (39, true, 18), (41, true, 18), (44, true, 26), (46, true, 18), (48, true, 10), (50, true, 8), (51, true, 16), (52, true, 2), (55, true, 6), (57, true, 12), (58, true, 26), (59, true, 18), (60, true, 18), (62, true, 18), (63, true, 18), (66, true, 8), (67, true, 10), (68, true, 8), (69, true, 16), (70, true, 2), (73, true, 18), (74, true, 4), (75, true, 14), (77, true, 6), (79, true, 12), (81, true, 4), (82, true, 22), (83, true, 18), (84, true, 8), (85, true, 18), (87, true, 18), (90, true, 10), (91, true, 8), (93, true, 9), (94, true, 8), (95, true, 34), (96, true, 34), (97, true, 34), (98, true, 34), (99, true, 34), (100, true, 34), (102, true, 34), (103, true, 34), (104, true, 34), (105, true, 34), (106, true, 34), (107, true, 178), (108, true, 34), (109, true, 34), (111, true, 212), (112, false, 144)])
    (bcert := [(102, false, 26), (108, false, 26), (116, false, 26), (612, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1023J485t1_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1023 485 1 ++ [⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse4)
    (cert := [(0, true, 38), (1, true, 38), (3, true, 38), (4, true, 60), (5, true, 60), (6, true, 90), (7, true, 118), (8, true, 80), (9, true, 38), (12, true, 38), (13, true, 38), (15, true, 30), (17, true, 22), (20, true, 22), (21, true, 14), (22, true, 16), (24, true, 60), (25, true, 60), (26, true, 123), (27, true, 101), (28, true, 11), (29, true, 101), (30, true, 60), (31, true, 22), (32, true, 112), (34, true, 30), (35, true, 22), (37, true, 22), (39, true, 16), (40, true, 6), (42, true, 22), (43, true, 30), (45, true, 22), (47, true, 16), (49, true, 6), (53, true, 22), (54, true, 8), (55, true, 4), (56, true, 10), (58, true, 30), (59, true, 22), (61, true, 22), (62, true, 22), (64, true, 6), (65, true, 16), (66, true, 30), (69, true, 22), (71, true, 10), (72, true, 12), (76, true, 22), (78, true, 22), (80, true, 8), (82, true, 22), (83, true, 22), (85, true, 24), (86, true, 6), (88, true, 8), (89, true, 14), (90, true, 20), (92, true, 2), (93, true, 11), (94, true, 8), (95, true, 38), (96, true, 38), (97, true, 38), (98, true, 118), (100, true, 38), (101, true, 38), (102, true, 38), (103, true, 38), (104, true, 38), (105, true, 38), (106, true, 38), (107, true, 38), (108, true, 38), (109, true, 38), (110, true, 118), (111, true, 38), (112, true, 38), (113, false, 90), (114, false, 80)])
    (bcert := [(102, false, 30), (108, false, 30), (116, false, 30), (612, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1023J485t1_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
