import ProofLab.Erdos1011N41S10A4L5R127J101T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse3)
    (cert := [(4, true, 6), (15, true, 6), (16, true, 2), (28, true, 2), (31, true, 2), (33, true, 2), (45, true, 2), (49, true, 2), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (56, true, 2), (64, true, 2), (66, true, 2), (69, true, 2), (78, true, 4), (80, true, 4), (83, true, 4), (87, true, 1), (98, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1260, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1260, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J101t3_sparse3)
    (cert := [(0, true, 290), (1, true, 330), (2, true, 90), (3, true, 330), (4, true, 3395), (5, true, 330), (6, true, 330), (7, true, 330), (8, true, 240), (9, true, 150), (10, true, 180), (11, true, 120), (12, true, 210), (13, true, 330), (14, true, 330), (16, true, 640), (17, true, 40), (18, true, 2755), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 970), (29, true, 40), (30, true, 485), (31, true, 485), (32, true, 3065), (33, true, 970), (34, true, 40), (35, true, 40), (36, true, 40), (37, true, 40), (38, true, 40), (39, true, 330), (40, true, 40), (41, true, 40), (42, true, 40), (43, true, 40), (44, true, 970), (46, true, 40), (47, true, 640), (48, true, 330), (54, true, 388), (55, true, 194), (56, true, 388), (57, true, 40), (58, true, 40), (59, true, 10), (60, true, 30), (61, true, 40), (62, true, 20), (63, true, 20), (64, true, 970), (65, true, 40), (66, true, 970), (67, true, 388), (68, true, 194), (69, true, 388), (70, true, 40), (71, true, 10), (72, true, 30), (73, true, 40), (74, true, 40), (75, true, 40), (76, true, 40), (77, true, 565), (78, true, 1375), (79, true, 40), (80, true, 1940), (81, true, 58), (82, true, 1998), (84, true, 40), (85, true, 40), (86, true, 40), (87, true, 445), (88, true, 330), (89, true, 330), (90, true, 330), (91, true, 330), (92, true, 290), (93, true, 330), (94, true, 2755), (95, true, 330), (97, false, 2755), (98, false, 3065)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J101t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
