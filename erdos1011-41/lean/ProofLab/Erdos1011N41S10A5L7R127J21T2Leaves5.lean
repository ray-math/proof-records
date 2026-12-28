import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse5)
    (cert := [(0, true, 24), (1, true, 24), (3, true, 24), (4, true, 24), (7, true, 24), (8, true, 24), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 2), (14, true, 13), (16, true, 13), (17, true, 12), (18, true, 4), (19, true, 4), (21, true, 8), (22, true, 5), (24, true, 13), (32, true, 24), (33, true, 24), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 13), (39, true, 13), (43, true, 20), (45, true, 13), (46, true, 13), (48, true, 11), (49, true, 2), (52, true, 13), (53, true, 20), (56, true, 13), (57, true, 7), (58, true, 6), (59, true, 11), (61, true, 22), (62, true, 6), (63, true, 12), (65, true, 4), (66, true, 4), (67, true, 11), (68, true, 24), (70, true, 4), (73, true, 20), (75, true, 20), (77, true, 11), (78, true, 16), (79, true, 11), (81, true, 1), (82, true, 24), (83, true, 11), (84, true, 4), (87, true, 7), (88, true, 6), (94, true, 24), (95, true, 24), (96, true, 24), (97, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse5)
    (cert := [(0, true, 276), (1, true, 276), (2, true, 276), (5, true, 276), (6, true, 276), (9, true, 276), (12, true, 276), (13, true, 12), (14, true, 144), (15, true, 144), (17, true, 230), (20, true, 12), (21, true, 132), (23, true, 144), (25, true, 276), (26, true, 276), (27, true, 276), (28, true, 276), (29, true, 132), (30, true, 276), (31, true, 276), (38, true, 144), (39, true, 108), (40, true, 36), (41, true, 138), (42, true, 46), (44, true, 46), (45, true, 144), (47, true, 144), (48, true, 108), (50, true, 36), (51, true, 144), (54, true, 230), (55, true, 144), (58, true, 144), (59, true, 132), (60, true, 24), (61, true, 276), (64, true, 230), (67, true, 168), (68, true, 132), (69, true, 132), (71, true, 138), (72, true, 46), (74, true, 46), (76, true, 230), (77, true, 120), (79, true, 276), (80, true, 36), (84, true, 276), (85, true, 60), (86, true, 96), (87, true, 115), (89, true, 29), (90, true, 276), (91, true, 276), (92, true, 1788)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
