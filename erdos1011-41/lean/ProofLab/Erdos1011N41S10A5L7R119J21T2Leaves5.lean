import ProofLab.Erdos1011N41S10A5L7R119J21T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse5)
    (cert := [(0, true, 60), (1, true, 14), (2, true, 60), (3, true, 60), (4, true, 14), (6, true, 46), (7, true, 60), (8, true, 10), (10, true, 60), (12, true, 60), (13, true, 60), (14, true, 60), (15, true, 60), (16, true, 60), (20, true, 36), (22, true, 46), (24, true, 36), (26, true, 36), (28, true, 60), (29, true, 444), (30, true, 60), (31, true, 60), (32, true, 60), (33, true, 444), (34, true, 384), (36, true, 36), (40, true, 46), (41, true, 24), (42, true, 12), (44, true, 36), (46, true, 36), (49, true, 14), (50, true, 32), (51, true, 24), (52, true, 12), (53, true, 36), (54, true, 36), (59, true, 46), (60, true, 46), (62, true, 96), (65, true, 46), (69, true, 4), (71, true, 28), (72, true, 14), (74, true, 36), (77, true, 24), (78, true, 60), (81, true, 12), (83, true, 24), (84, true, 12), (86, true, 60), (87, true, 36), (88, true, 18), (90, true, 5), (91, true, 7), (92, true, 60), (93, true, 60), (94, true, 444), (95, true, 444), (96, true, 180), (97, true, 60), (98, false, 384)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 2 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t2_sparse5)
    (cert := [(0, true, 42), (5, true, 42), (9, true, 42), (11, true, 42), (13, true, 42), (14, true, 42), (15, true, 42), (16, true, 42), (17, true, 42), (18, true, 26), (19, true, 12), (21, true, 16), (22, true, 36), (23, true, 18), (25, true, 16), (27, true, 16), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 42), (32, true, 160), (33, true, 160), (35, true, 42), (37, true, 16), (38, true, 42), (39, true, 12), (42, true, 16), (43, true, 118), (45, true, 16), (47, true, 16), (48, true, 42), (50, true, 12), (52, true, 16), (53, true, 16), (55, true, 14), (56, true, 2), (57, true, 30), (58, true, 24), (60, true, 42), (61, true, 12), (63, true, 28), (64, true, 42), (66, true, 12), (67, true, 42), (68, true, 18), (69, true, 6), (70, true, 30), (73, true, 16), (75, true, 26), (76, true, 10), (79, true, 10), (80, true, 24), (82, true, 16), (85, true, 70), (89, true, 16), (90, true, 11), (93, true, 42), (94, true, 42), (95, true, 160), (96, true, 244), (97, true, 42), (98, true, 42), (99, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
