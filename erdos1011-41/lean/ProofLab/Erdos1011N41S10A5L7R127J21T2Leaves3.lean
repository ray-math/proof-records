import ProofLab.Erdos1011N41S10A5L7R127J21T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse3)
    (cert := [(0, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (9, true, 20), (11, true, 99), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (19, true, 40), (20, true, 20), (21, true, 10), (22, true, 30), (24, true, 12), (25, true, 20), (26, true, 10), (27, true, 20), (28, true, 10), (29, true, 32), (30, true, 20), (31, true, 99), (32, true, 259), (33, true, 20), (34, true, 12), (35, true, 30), (36, true, 79), (37, true, 239), (41, true, 12), (42, true, 30), (43, true, 10), (44, true, 20), (45, true, 20), (46, true, 10), (47, true, 20), (48, true, 10), (50, true, 12), (52, true, 10), (53, true, 20), (54, true, 20), (55, true, 10), (58, true, 90), (61, true, 8), (62, true, 4), (63, true, 90), (68, true, 12), (70, true, 4), (72, true, 8), (76, true, 90), (80, true, 90), (81, true, 6), (82, true, 24), (84, true, 20), (86, true, 32), (87, true, 99), (88, true, 20), (89, true, 259), (90, false, 12), (91, true, 20), (92, false, 79), (94, false, 269)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(745, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t2_sparse3)
    (cert := [(1, true, 6), (2, true, 10), (4, true, 4), (5, true, 6), (6, true, 12), (7, true, 2), (8, true, 8), (9, true, 4), (10, true, 8), (12, true, 8), (13, true, 2), (14, true, 12), (15, true, 2), (17, true, 8), (18, true, 2), (19, true, 20), (23, true, 30), (29, true, 126), (30, true, 12), (31, true, 20), (33, true, 10), (34, true, 116), (36, true, 10), (38, true, 12), (39, true, 12), (40, true, 138), (41, true, 30), (49, true, 10), (50, true, 10), (51, true, 10), (56, true, 12), (57, true, 12), (59, true, 6), (60, true, 30), (64, true, 12), (65, true, 12), (66, true, 6), (67, true, 30), (69, true, 20), (71, true, 10), (73, true, 6), (74, true, 12), (75, true, 12), (77, true, 10), (78, true, 10), (79, true, 10), (83, true, 15), (84, true, 10), (86, true, 126), (87, true, 20), (88, true, 10), (90, false, 116), (91, true, 12), (92, false, 10), (94, true, 162)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
