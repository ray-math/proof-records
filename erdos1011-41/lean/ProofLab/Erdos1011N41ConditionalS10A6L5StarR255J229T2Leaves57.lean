import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse57
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse57)
    (cert := [(3, true, 7), (4, true, 4), (5, true, 7), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 7), (11, true, 1), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 4), (17, true, 4), (19, true, 4), (21, true, 7), (22, true, 7), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 15), (28, true, 3), (29, true, 43), (30, true, 4), (31, true, 66), (32, true, 7), (34, true, 4), (35, true, 7), (36, true, 3), (37, true, 3), (38, true, 148), (39, true, 7), (40, true, 7), (41, true, 7), (42, true, 7), (43, true, 7), (45, true, 15), (46, true, 1), (47, true, 2), (48, true, 3), (49, true, 36), (53, true, 3), (54, true, 9), (55, true, 3), (56, true, 9), (58, true, 8), (59, true, 12), (61, true, 3), (62, true, 5), (63, true, 7), (64, true, 7), (65, true, 7), (66, true, 7), (68, true, 15), (69, true, 3), (70, true, 3), (71, true, 7), (72, true, 7), (73, true, 7), (75, true, 15), (76, true, 3), (77, true, 3), (78, true, 7), (79, true, 7), (80, true, 15), (81, true, 3), (82, true, 3), (83, true, 7), (84, true, 15), (86, true, 3), (88, true, 15), (89, true, 3), (90, true, 3), (92, true, 3), (93, true, 1), (94, true, 7), (95, true, 7), (96, true, 7), (97, true, 3), (99, true, 7), (100, true, 7), (101, true, 7), (102, true, 7), (103, true, 13), (109, true, 3), (110, false, 3), (111, true, 43), (112, false, 66), (113, false, 148), (114, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse57_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse57)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 8), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 10), (38, true, 2), (44, true, 2), (50, true, 2), (51, true, 6), (52, true, 12), (56, true, 4), (57, true, 4), (59, true, 4), (60, true, 4), (67, true, 2), (74, true, 2), (80, true, 2), (85, true, 2), (87, true, 2), (91, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 10), (111, true, 2), (112, false, 8), (113, false, 2), (114, true, 8), (115, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse57_subset r hr

end ProofLab.Erdos1011N41
