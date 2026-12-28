import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse276

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf552 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse276)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (8, true, 84), (12, true, 84), (14, true, 84), (16, true, 84), (17, true, 84), (19, true, 70), (20, true, 24), (21, true, 24), (24, true, 154), (27, true, 154), (30, true, 154), (32, true, 24), (34, true, 24), (36, true, 24), (37, true, 24), (39, true, 24), (40, true, 84), (41, true, 14), (42, true, 56), (43, true, 84), (44, true, 42), (45, true, 28), (46, true, 84), (47, true, 70), (49, true, 24), (51, true, 12), (52, true, 12), (54, true, 24), (56, true, 24), (57, true, 84), (58, true, 70), (60, true, 84), (61, true, 42), (62, true, 28), (63, true, 84), (64, true, 14), (65, true, 56), (66, true, 24), (69, true, 24), (70, true, 24), (73, true, 24), (74, true, 308), (76, true, 24), (78, true, 308), (80, true, 154), (82, true, 308), (84, true, 154), (86, true, 24), (87, true, 12), (88, true, 12), (90, true, 12), (91, true, 12), (93, true, 24), (94, true, 24), (95, true, 24), (96, true, 53), (98, true, 84), (99, true, 84), (100, true, 84), (101, true, 84), (102, true, 84), (103, true, 84), (106, true, 84), (109, false, 1778)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse276_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf553 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse276)
    (cert := [(2, true, 9), (3, true, 60), (4, true, 39), (5, true, 21), (6, true, 21), (7, true, 33), (9, true, 60), (10, true, 60), (11, true, 51), (12, true, 60), (13, true, 9), (15, true, 60), (16, true, 60), (17, true, 60), (18, true, 54), (19, true, 50), (20, true, 6), (21, true, 6), (22, true, 60), (23, true, 30), (24, true, 20), (25, true, 60), (26, true, 50), (28, true, 60), (29, true, 10), (30, true, 40), (31, true, 6), (33, true, 6), (35, true, 6), (37, true, 6), (38, true, 6), (42, true, 110), (45, true, 110), (48, true, 110), (50, true, 6), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 30), (58, true, 60), (59, true, 20), (60, true, 10), (61, true, 60), (62, true, 40), (63, true, 50), (64, true, 60), (67, true, 6), (68, true, 6), (71, true, 6), (72, true, 6), (75, true, 220), (77, true, 6), (79, true, 220), (81, true, 110), (83, true, 220), (85, true, 110), (86, true, 6), (88, true, 6), (89, true, 6), (92, true, 6), (94, true, 6), (95, true, 6), (96, true, 49), (97, true, 18), (99, true, 60), (100, true, 60), (101, true, 39), (102, true, 60), (103, true, 60), (106, true, 60), (110, false, 1324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse276_subset r hr


end ProofLab.Erdos1011N41
