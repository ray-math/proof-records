import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse92
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf184 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse92)
    (cert := [(0, true, 2), (1, true, 3), (2, true, 6), (3, true, 5), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 3), (9, true, 6), (10, true, 6), (12, true, 6), (13, true, 6), (14, true, 4), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 4), (20, true, 4), (22, true, 4), (23, true, 4), (25, true, 4), (26, true, 2), (27, true, 8), (28, true, 1), (29, true, 1), (30, true, 33), (31, true, 3), (32, true, 30), (33, true, 3), (34, true, 3), (35, true, 6), (36, true, 3), (39, true, 3), (40, true, 3), (41, true, 6), (42, true, 4), (43, true, 90), (46, true, 4), (48, true, 4), (50, true, 4), (52, true, 4), (54, true, 10), (55, true, 1), (56, true, 1), (57, true, 3), (58, true, 6), (59, true, 24), (60, true, 3), (62, true, 6), (63, true, 6), (64, true, 9), (65, true, 3), (66, true, 3), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 10), (72, true, 1), (73, true, 1), (75, true, 4), (77, true, 4), (79, true, 4), (81, true, 10), (82, true, 1), (83, true, 1), (85, true, 4), (87, true, 4), (89, true, 10), (90, true, 1), (91, true, 1), (93, true, 4), (94, true, 10), (95, true, 1), (97, true, 10), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 2), (103, true, 6), (104, true, 6), (105, true, 6), (106, true, 1), (107, true, 6), (108, true, 6), (109, true, 6), (110, true, 6), (111, true, 9), (115, true, 12), (116, false, 33), (117, true, 30), (118, false, 24), (122, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse92_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf185 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(724, (1 : Int))], some (1 : Int), none⟩, ⟨[(728, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse92)
    (cert := [(0, true, 26), (1, true, 46), (2, true, 46), (3, true, 46), (4, true, 46), (5, true, 46), (6, true, 46), (7, true, 79), (8, true, 46), (9, true, 46), (11, true, 46), (12, true, 46), (14, true, 20), (15, true, 23), (16, true, 23), (17, true, 23), (18, true, 20), (19, true, 14), (21, true, 6), (22, true, 20), (24, true, 20), (25, true, 20), (26, true, 32), (27, true, 34), (30, true, 530), (31, true, 23), (32, true, 220), (33, true, 23), (34, true, 23), (35, true, 46), (36, true, 23), (37, true, 33), (38, true, 33), (40, true, 56), (41, true, 46), (42, true, 20), (44, true, 46), (45, true, 20), (47, true, 20), (49, true, 20), (51, true, 20), (53, true, 66), (57, true, 23), (58, true, 46), (59, true, 174), (60, true, 23), (61, true, 10), (62, true, 36), (63, true, 46), (64, true, 69), (65, true, 23), (66, true, 23), (67, true, 20), (68, true, 20), (69, true, 20), (70, true, 20), (71, true, 66), (74, true, 20), (76, true, 20), (78, true, 20), (80, true, 66), (84, true, 20), (86, true, 20), (88, true, 66), (92, true, 20), (94, true, 66), (96, true, 66), (101, true, 20), (102, true, 3), (103, true, 46), (104, true, 46), (105, true, 46), (107, true, 46), (108, true, 46), (109, true, 46), (110, true, 46), (111, true, 69), (112, false, 33), (113, false, 33), (115, true, 102), (116, false, 530), (117, true, 220), (118, false, 174), (122, true, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse92_subset r hr

end ProofLab.Erdos1011N41
