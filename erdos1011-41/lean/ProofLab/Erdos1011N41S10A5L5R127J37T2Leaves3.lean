import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse3)
    (cert := [(0, true, 78), (1, true, 84), (4, true, 6), (5, true, 84), (6, true, 60), (7, true, 66), (9, true, 12), (10, true, 6), (11, true, 24), (12, true, 84), (13, true, 36), (14, true, 84), (17, true, 84), (18, true, 72), (23, true, 48), (25, true, 48), (26, true, 48), (29, true, 16), (30, true, 48), (33, true, 48), (34, true, 84), (35, true, 84), (36, true, 84), (37, true, 252), (39, true, 84), (42, true, 24), (43, true, 24), (45, true, 48), (46, true, 48), (49, true, 64), (51, true, 24), (52, true, 24), (53, true, 36), (54, true, 12), (56, true, 48), (57, true, 48), (60, true, 20), (61, true, 44), (63, true, 48), (65, true, 60), (67, true, 48), (69, true, 24), (72, true, 64), (77, true, 132), (80, true, 12), (81, true, 84), (82, true, 36), (83, true, 12), (85, true, 12), (87, true, 4), (88, true, 20), (89, true, 40), (91, true, 64), (94, true, 84), (95, true, 12), (96, true, 36), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 6), (102, true, 29), (103, true, 7), (106, true, 78), (107, true, 18), (108, true, 84), (109, true, 84), (110, true, 84), (111, true, 84), (112, true, 84), (113, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse3)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 44), (5, true, 88), (6, true, 88), (7, true, 88), (8, true, 44), (15, true, 88), (16, true, 88), (19, true, 88), (20, true, 154), (21, true, 4), (22, true, 4), (24, true, 4), (27, true, 4), (28, true, 4), (30, true, 70), (31, true, 88), (32, true, 88), (34, true, 88), (35, true, 88), (36, true, 88), (38, true, 88), (39, true, 88), (40, true, 1008), (41, true, 4), (44, true, 4), (47, true, 4), (48, true, 4), (50, true, 246), (55, true, 4), (58, true, 4), (59, true, 4), (62, true, 246), (64, true, 4), (65, true, 88), (66, true, 88), (68, true, 66), (70, true, 4), (71, true, 68), (72, true, 88), (73, true, 14), (74, true, 76), (75, true, 88), (76, true, 88), (78, true, 44), (79, true, 22), (81, true, 88), (82, true, 88), (84, true, 66), (86, true, 4), (90, true, 246), (92, true, 246), (93, true, 88), (94, true, 88), (96, true, 44), (97, true, 22), (104, true, 4), (105, true, 117), (106, true, 88), (108, true, 44), (109, true, 88), (110, true, 88), (111, true, 88), (112, true, 88), (113, true, 88), (114, false, 1008)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
