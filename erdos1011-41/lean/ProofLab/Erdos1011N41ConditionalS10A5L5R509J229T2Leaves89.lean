import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Sparse89
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse89)
    (cert := [(0, true, 206), (1, true, 66), (2, true, 66), (4, true, 80), (5, true, 57), (9, true, 186), (11, true, 186), (12, true, 186), (14, true, 83), (15, true, 83), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 166), (23, true, 20), (24, true, 83), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 14), (32, true, 6), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 226), (40, true, 226), (41, true, 40), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 518), (49, true, 83), (50, true, 94), (51, true, 155), (52, true, 83), (53, true, 103), (54, true, 43), (55, true, 103), (56, true, 20), (57, true, 32), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 166), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (71, true, 166), (73, true, 20), (74, true, 20), (75, true, 20), (76, true, 166), (77, true, 20), (78, true, 6), (79, true, 14), (80, true, 20), (81, true, 166), (84, true, 66), (86, true, 72), (87, true, 28), (88, true, 46), (89, true, 30), (90, true, 24), (91, true, 66), (92, true, 20), (93, true, 83), (94, true, 57), (95, true, 69), (96, true, 123), (97, true, 166), (99, true, 166), (100, true, 20), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 20), (105, true, 20), (106, true, 12), (107, true, 8), (108, true, 6), (109, true, 14), (110, true, 20), (111, true, 20), (112, true, 20), (113, true, 20), (114, true, 20), (115, true, 83), (116, true, 206), (117, true, 206), (118, true, 206), (119, true, 206), (120, true, 40), (121, true, 206), (122, true, 206), (123, true, 246), (124, true, 206), (125, true, 186), (126, true, 20), (128, true, 20), (129, true, 452), (130, false, 40), (131, false, 20), (132, false, 32), (134, false, 518), (135, true, 258), (136, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse89)
    (cert := [(0, true, 25), (1, true, 1), (2, true, 1), (3, true, 6), (4, true, 10), (5, true, 15), (6, true, 11), (7, true, 2), (8, true, 2), (9, true, 25), (10, true, 11), (12, true, 25), (13, true, 9), (14, true, 9), (15, true, 9), (22, true, 18), (24, true, 9), (39, true, 39), (40, true, 39), (41, true, 14), (48, true, 41), (49, true, 9), (50, true, 11), (51, true, 16), (52, true, 9), (53, true, 3), (54, true, 8), (55, true, 16), (64, true, 18), (71, true, 7), (72, true, 11), (76, true, 18), (81, true, 3), (82, true, 11), (83, true, 4), (85, true, 7), (86, true, 11), (90, true, 7), (91, true, 11), (93, true, 9), (94, true, 11), (96, true, 16), (97, true, 18), (98, true, 2), (99, true, 16), (115, true, 9), (116, true, 25), (117, true, 25), (118, true, 25), (119, true, 25), (120, true, 7), (121, true, 25), (122, true, 25), (123, true, 39), (124, true, 25), (125, true, 25), (127, true, 7), (129, true, 78), (130, false, 14), (134, false, 41), (135, true, 39), (136, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R509J229t2_sparse89_subset r hr

end ProofLab.Erdos1011N41
