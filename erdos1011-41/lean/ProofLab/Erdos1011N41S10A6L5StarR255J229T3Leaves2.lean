import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse2)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 10), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (14, true, 20), (15, true, 5), (16, true, 20), (17, true, 10), (18, true, 10), (20, true, 10), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 15), (26, true, 5), (27, true, 20), (28, true, 40), (30, true, 10), (32, true, 230), (33, true, 10), (34, true, 10), (36, true, 10), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 10), (43, true, 10), (44, true, 40), (45, true, 10), (46, true, 10), (47, true, 12), (48, true, 12), (49, true, 6), (50, true, 12), (51, true, 12), (52, true, 6), (53, true, 2), (54, true, 22), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 20), (65, true, 40), (67, true, 10), (68, true, 10), (69, true, 20), (70, true, 20), (71, true, 20), (72, true, 40), (74, true, 10), (75, true, 10), (76, true, 20), (77, true, 20), (78, true, 40), (80, true, 10), (81, true, 10), (82, true, 5), (83, true, 15), (84, true, 40), (86, true, 10), (87, true, 40), (89, true, 10), (90, true, 10), (92, true, 10), (93, true, 20), (95, true, 20), (98, true, 10), (99, true, 20), (100, true, 20), (101, true, 20), (102, true, 20), (103, false, 10), (104, false, 230), (105, true, 20), (106, false, 410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩, ⟨[(69, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩, ⟨[(69, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse2)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 20), (6, true, 30), (7, true, 30), (8, true, 10), (9, true, 30), (10, true, 10), (11, true, 10), (12, true, 30), (13, true, 30), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (29, true, 10), (31, true, 20), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (44, true, 10), (47, true, 12), (49, true, 8), (50, true, 2), (51, true, 4), (52, true, 14), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 8), (57, true, 20), (60, true, 20), (66, true, 10), (73, true, 10), (79, true, 10), (85, true, 10), (88, true, 10), (91, true, 5), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 20), (97, true, 30), (98, true, 20), (99, true, 30), (100, true, 30), (101, true, 30), (102, true, 10), (103, false, 20), (105, true, 10), (106, true, 30), (108, false, 20), (110, false, 10), (111, false, 20), (113, false, 70), (114, false, 20), (115, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
