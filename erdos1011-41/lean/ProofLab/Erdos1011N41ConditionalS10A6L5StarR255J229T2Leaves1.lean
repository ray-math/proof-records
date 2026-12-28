import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse1
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 22), (3, true, 12), (4, true, 20), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (12, true, 20), (14, true, 22), (15, true, 2), (16, true, 22), (17, true, 22), (18, true, 22), (20, true, 22), (21, true, 22), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 10), (28, true, 14), (29, true, 2), (30, true, 2), (31, true, 22), (32, true, 22), (33, true, 118), (35, true, 22), (36, true, 12), (37, true, 10), (38, true, 76), (39, true, 24), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 24), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 26), (53, true, 14), (54, true, 26), (55, true, 18), (57, true, 26), (58, true, 36), (60, true, 34), (61, true, 44), (62, true, 44), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 24), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (75, true, 24), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 24), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 22), (88, true, 2), (89, true, 24), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 9), (95, true, 22), (96, true, 22), (97, true, 22), (100, true, 22), (101, true, 22), (102, true, 22), (103, true, 10), (104, false, 22), (105, false, 98), (106, false, 2), (107, true, 24), (108, true, 22), (110, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (17, true, 10), (18, true, 4), (19, true, 6), (20, true, 10), (21, true, 10), (28, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (37, true, 10), (38, true, 30), (39, true, 10), (41, true, 60), (48, true, 10), (51, true, 8), (52, true, 12), (54, true, 6), (56, true, 14), (57, true, 12), (58, true, 22), (59, true, 2), (60, true, 8), (61, true, 20), (62, true, 20), (68, true, 10), (74, true, 10), (81, true, 10), (87, true, 10), (90, true, 10), (94, true, 5), (96, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (104, false, 10), (105, false, 40), (107, true, 10), (108, true, 10), (110, true, 10), (111, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse1_subset r hr

end ProofLab.Erdos1011N41
