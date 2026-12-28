import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse185
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf370 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse185)
    (cert := [(0, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (9, true, 20), (10, true, 55), (11, true, 55), (12, true, 55), (14, true, 20), (16, true, 20), (17, true, 20), (19, true, 20), (21, true, 20), (22, true, 110), (23, true, 20), (26, true, 740), (28, true, 55), (30, true, 110), (31, true, 55), (32, true, 55), (33, true, 110), (35, true, 110), (36, true, 110), (38, true, 20), (40, true, 90), (41, true, 20), (43, true, 20), (45, true, 20), (48, true, 20), (49, true, 130), (55, true, 66), (56, true, 66), (57, true, 33), (58, true, 110), (59, true, 66), (60, true, 66), (61, true, 33), (62, true, 11), (63, true, 121), (66, true, 55), (67, true, 55), (68, true, 55), (69, true, 110), (70, true, 20), (72, true, 20), (75, true, 20), (77, true, 20), (78, true, 130), (82, true, 20), (85, true, 20), (87, true, 20), (88, true, 130), (93, true, 20), (95, true, 20), (96, true, 130), (101, true, 10), (102, true, 10), (104, true, 130), (107, true, 70), (108, true, 60), (112, true, 20), (113, true, 35), (114, true, 110), (115, true, 110), (116, true, 110), (117, true, 110), (119, true, 90), (120, true, 110), (121, true, 110), (122, true, 110), (124, true, 110), (126, true, 110), (127, true, 90), (131, true, 110), (132, false, 740), (133, true, 110), (134, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse185_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf371 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse185)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 4), (24, true, 1), (25, true, 1), (27, true, 20), (28, true, 1), (29, true, 42), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (47, true, 2), (50, true, 4), (51, true, 1), (52, true, 1), (53, true, 17), (54, true, 18), (55, true, 1), (56, true, 1), (57, true, 1), (60, true, 3), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (79, true, 4), (80, true, 1), (81, true, 1), (83, true, 2), (84, true, 2), (86, true, 2), (89, true, 4), (90, true, 1), (91, true, 1), (92, true, 2), (94, true, 2), (97, true, 4), (98, true, 1), (99, true, 1), (100, true, 2), (103, true, 4), (105, true, 1), (106, true, 4), (109, true, 1), (110, true, 1), (111, true, 1), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 1), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (124, true, 4), (125, false, 2), (126, true, 2), (127, true, 2), (128, true, 17), (131, true, 2), (132, true, 20), (133, false, 42), (134, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse185_subset r hr

end ProofLab.Erdos1011N41
