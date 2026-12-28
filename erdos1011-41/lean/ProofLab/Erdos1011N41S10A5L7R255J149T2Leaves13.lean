import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse13)
    (cert := [(0, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 18), (9, true, 24), (10, true, 24), (11, true, 24), (13, true, 24), (15, true, 24), (16, true, 6), (17, true, 24), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (26, true, 22), (28, true, 1), (29, true, 24), (30, true, 12), (31, true, 24), (32, true, 12), (33, true, 48), (34, true, 12), (36, true, 12), (37, true, 66), (42, true, 12), (43, true, 23), (44, true, 18), (45, true, 12), (46, true, 6), (47, true, 12), (48, true, 24), (50, true, 24), (52, true, 23), (55, true, 36), (57, true, 24), (59, true, 6), (60, true, 18), (63, true, 18), (64, true, 18), (65, true, 6), (66, true, 12), (69, true, 23), (71, true, 1), (73, true, 22), (74, true, 2), (75, true, 18), (76, true, 1), (77, true, 2), (78, true, 11), (79, true, 1), (82, true, 24), (83, true, 24), (84, true, 24), (85, true, 24), (86, false, 30), (87, false, 12), (88, false, 24), (89, true, 60), (90, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse13)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (5, true, 37), (7, true, 8), (8, true, 6), (9, true, 8), (12, true, 8), (13, true, 45), (14, true, 8), (15, true, 10), (17, true, 8), (18, true, 12), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 8), (27, true, 8), (28, true, 4), (29, true, 8), (30, true, 10), (31, true, 8), (32, true, 10), (34, true, 35), (35, true, 72), (36, true, 10), (38, true, 23), (39, true, 35), (40, true, 35), (41, true, 22), (43, true, 20), (44, true, 20), (46, true, 10), (47, true, 30), (49, true, 15), (51, true, 5), (53, true, 20), (54, true, 30), (56, true, 5), (58, true, 15), (61, true, 20), (62, true, 37), (64, true, 30), (66, true, 2), (67, true, 8), (68, true, 8), (69, true, 4), (70, true, 8), (72, true, 20), (76, true, 20), (78, true, 10), (80, true, 8), (81, true, 8), (83, true, 8), (84, true, 8), (85, true, 8), (86, false, 20), (87, false, 47), (88, false, 20), (89, true, 35), (90, true, 93), (92, false, 32), (93, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse13_subset r hr


end ProofLab.Erdos1011N41
