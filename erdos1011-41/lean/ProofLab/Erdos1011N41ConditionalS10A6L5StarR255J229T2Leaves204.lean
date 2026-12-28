import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse204
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf408 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse204)
    (cert := [(0, true, 110), (1, true, 110), (3, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 30), (10, true, 55), (11, true, 55), (12, true, 55), (13, true, 10), (14, true, 20), (15, true, 30), (16, true, 10), (17, true, 20), (18, true, 30), (19, true, 30), (20, true, 50), (21, true, 90), (22, true, 110), (23, true, 55), (24, true, 890), (26, true, 55), (27, true, 55), (30, true, 110), (32, true, 80), (33, true, 30), (34, true, 110), (36, true, 110), (37, true, 110), (38, true, 110), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 140), (47, true, 66), (48, true, 66), (49, true, 33), (50, true, 55), (51, true, 55), (52, true, 55), (53, true, 110), (55, true, 66), (56, true, 66), (57, true, 33), (58, true, 11), (59, true, 121), (60, true, 30), (61, true, 30), (62, true, 30), (63, true, 30), (65, true, 140), (66, true, 30), (67, true, 30), (68, true, 30), (70, true, 140), (71, true, 30), (72, true, 30), (74, true, 140), (75, true, 30), (77, true, 30), (78, true, 110), (80, true, 140), (84, true, 30), (85, true, 25), (87, true, 110), (88, true, 110), (89, true, 110), (91, true, 110), (92, true, 80), (93, true, 110), (94, true, 110), (98, true, 110), (99, true, 80), (106, true, 110), (107, true, 110), (108, true, 220), (109, true, 110), (110, false, 890)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse204_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf409 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse204)
    (cert := [(0, true, 7), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 7), (6, true, 7), (7, true, 1), (8, true, 1), (10, true, 2), (11, true, 2), (12, true, 2), (20, true, 4), (22, true, 26), (23, true, 2), (25, true, 7), (26, true, 2), (27, true, 2), (28, true, 3), (29, true, 6), (30, true, 7), (31, true, 6), (32, true, 3), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 7), (44, true, 4), (45, true, 26), (46, true, 19), (47, true, 5), (48, true, 5), (50, true, 1), (51, true, 5), (54, true, 4), (55, true, 5), (56, true, 5), (59, true, 4), (64, true, 4), (69, true, 4), (73, true, 4), (76, true, 4), (79, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (85, true, 2), (86, true, 6), (87, true, 6), (88, true, 7), (89, true, 7), (90, true, 7), (91, true, 7), (92, true, 7), (93, true, 7), (94, true, 7), (95, true, 6), (96, true, 3), (97, true, 3), (98, true, 13), (99, true, 9), (101, true, 26), (102, true, 4), (103, true, 4), (106, true, 14), (107, true, 7), (108, true, 7), (109, true, 26), (110, true, 7), (111, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse204_subset r hr

end ProofLab.Erdos1011N41
