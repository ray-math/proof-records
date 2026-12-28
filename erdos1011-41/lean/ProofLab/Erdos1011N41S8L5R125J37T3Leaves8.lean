import ProofLab.Erdos1011N41S8L5R125J37T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse8)
    (cert := [(0, true, 40), (1, true, 49), (3, true, 49), (4, true, 40), (6, true, 54), (7, true, 40), (8, true, 54), (9, true, 30), (12, true, 5), (13, true, 5), (15, true, 14), (17, true, 5), (18, true, 14), (19, true, 196), (20, true, 140), (22, true, 14), (23, true, 16), (26, true, 14), (30, true, 54), (32, true, 5), (33, true, 14), (34, true, 10), (35, true, 35), (37, true, 54), (38, true, 35), (39, true, 10), (42, true, 54), (47, true, 40), (49, true, 12), (50, true, 2), (54, true, 5), (55, true, 14), (56, true, 20), (57, true, 25), (58, true, 14), (59, true, 14), (62, true, 10), (63, true, 10), (66, true, 14), (67, true, 19), (68, true, 14), (73, true, 5), (74, true, 15), (75, true, 180), (76, true, 14), (77, true, 40), (79, true, 14), (81, true, 196), (82, false, 154), (84, false, 16), (85, true, 54), (86, true, 49), (87, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t3_sparse8)
    (cert := [(0, true, 5), (1, true, 23), (2, true, 8), (3, true, 12), (5, true, 4), (6, true, 8), (10, true, 12), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 3), (16, true, 8), (17, true, 4), (19, true, 45), (20, true, 22), (21, true, 15), (24, true, 8), (25, true, 16), (27, true, 8), (28, true, 8), (29, true, 8), (31, true, 3), (32, true, 4), (34, true, 12), (36, true, 92), (40, true, 12), (41, true, 8), (43, true, 2), (44, true, 1), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 4), (57, true, 12), (60, true, 4), (61, true, 4), (64, true, 8), (65, true, 8), (67, true, 7), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 3), (73, true, 1), (75, true, 38), (76, true, 16), (77, true, 8), (78, true, 8), (80, false, 8), (81, true, 45), (82, false, 22), (83, false, 15), (84, true, 24), (85, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
