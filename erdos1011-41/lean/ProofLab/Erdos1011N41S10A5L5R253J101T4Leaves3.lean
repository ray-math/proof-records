import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 4), (6, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (17, true, 2), (18, true, 2), (20, true, 4), (21, true, 2), (23, true, 2), (24, true, 6), (26, true, 6), (28, true, 2), (29, true, 4), (30, true, 6), (32, true, 6), (34, true, 12), (36, true, 2), (37, true, 50), (38, true, 2), (39, true, 2), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 4), (45, true, 2), (46, true, 12), (48, true, 2), (50, true, 6), (51, true, 2), (54, true, 4), (55, true, 2), (56, true, 2), (58, true, 2), (61, true, 4), (63, true, 4), (64, true, 6), (66, true, 6), (68, true, 6), (70, true, 12), (72, true, 6), (73, true, 4), (74, true, 2), (75, true, 6), (78, true, 12), (79, true, 2), (80, true, 4), (81, true, 12), (83, true, 12), (84, true, 12), (86, true, 2), (87, true, 4), (88, true, 2), (90, true, 2), (91, true, 2), (92, true, 1), (93, true, 2), (95, true, 4), (96, true, 4), (97, false, 50), (100, true, 4), (103, true, 4), (104, false, 26), (105, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse3)
    (cert := [(2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 2), (11, true, 1), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (23, true, 1), (25, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (33, true, 2), (35, true, 4), (36, true, 1), (37, true, 14), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 2), (52, true, 1), (53, true, 1), (55, true, 1), (57, true, 1), (59, true, 1), (60, true, 2), (62, true, 1), (65, true, 2), (67, true, 2), (69, true, 2), (71, true, 4), (72, true, 2), (73, true, 2), (76, true, 2), (77, true, 4), (79, true, 2), (82, true, 4), (83, true, 4), (85, true, 4), (86, true, 1), (89, true, 2), (90, true, 1), (91, true, 1), (93, true, 2), (94, true, 2), (95, true, 1), (96, true, 2), (97, false, 14), (102, true, 2), (103, true, 2), (104, false, 4), (105, true, 2), (106, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse3_subset r hr


end ProofLab.Erdos1011N41
