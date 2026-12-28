import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse1
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse1)
    (cert := [(0, true, 5), (1, true, 1), (2, true, 3), (5, true, 2), (7, true, 5), (8, true, 5), (9, true, 2), (10, true, 5), (11, true, 5), (12, true, 5), (14, true, 2), (15, true, 1), (16, true, 5), (17, true, 5), (18, true, 3), (19, true, 3), (20, true, 1), (23, true, 5), (24, true, 3), (26, true, 3), (28, true, 3), (29, true, 9), (30, true, 3), (31, true, 2), (32, true, 5), (33, true, 2), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 1), (38, true, 59), (41, true, 6), (43, true, 6), (45, true, 6), (46, true, 1), (48, true, 5), (51, true, 6), (53, true, 12), (54, true, 2), (56, true, 1), (58, true, 3), (60, true, 3), (62, true, 3), (63, true, 3), (64, true, 9), (65, true, 9), (66, true, 6), (67, true, 1), (68, true, 5), (70, true, 1), (72, true, 2), (75, true, 3), (77, true, 3), (79, true, 3), (80, true, 1), (81, true, 2), (86, true, 3), (87, true, 3), (88, true, 5), (89, true, 5), (90, true, 4), (91, true, 5), (92, true, 5), (93, true, 5), (94, true, 5), (95, true, 5), (97, true, 5), (98, true, 5), (99, true, 5), (100, false, 9), (101, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse1)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 3), (3, true, 7), (4, true, 5), (5, true, 4), (6, true, 2), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 4), (12, true, 10), (13, true, 6), (15, true, 2), (18, true, 6), (19, true, 6), (21, true, 2), (22, true, 10), (24, true, 6), (25, true, 4), (26, true, 2), (27, true, 96), (28, true, 6), (29, true, 18), (30, true, 6), (31, true, 4), (32, true, 10), (33, true, 4), (34, true, 10), (35, true, 8), (36, true, 12), (39, true, 10), (40, true, 12), (42, true, 12), (44, true, 12), (47, true, 10), (48, true, 2), (49, true, 10), (50, true, 2), (52, true, 24), (55, true, 6), (57, true, 2), (59, true, 4), (60, true, 6), (61, true, 6), (63, true, 6), (64, true, 18), (65, true, 21), (66, true, 12), (68, true, 10), (69, true, 2), (71, true, 4), (73, true, 2), (74, true, 6), (76, true, 6), (78, true, 6), (82, true, 4), (83, true, 2), (84, true, 4), (85, true, 2), (87, true, 6), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 8), (92, true, 10), (93, true, 10), (94, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 8), (100, false, 21), (101, true, 10), (102, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse1_subset r hr

end ProofLab.Erdos1011N41
