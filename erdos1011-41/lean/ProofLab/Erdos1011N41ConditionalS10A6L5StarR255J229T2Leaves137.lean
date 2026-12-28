import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse137
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf274 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse137)
    (cert := [(1, true, 4), (2, true, 3), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 1), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (23, true, 4), (24, true, 1), (26, true, 31), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 8), (34, true, 4), (35, true, 4), (36, true, 4), (38, true, 1), (40, true, 4), (41, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (48, true, 5), (50, true, 2), (51, true, 2), (53, true, 4), (55, true, 2), (56, true, 4), (57, true, 2), (58, true, 2), (60, true, 6), (61, true, 4), (62, true, 1), (64, true, 1), (67, true, 1), (69, true, 1), (70, true, 5), (72, true, 1), (74, true, 1), (76, true, 1), (78, true, 5), (81, true, 1), (84, true, 1), (85, true, 5), (87, true, 1), (89, true, 5), (91, true, 2), (92, true, 3), (93, true, 1), (94, true, 1), (95, true, 4), (98, true, 4), (99, true, 3), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 12), (106, true, 4), (108, true, 4), (109, true, 4), (110, true, 2), (112, true, 4), (113, false, 12), (114, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse137_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf275 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse137)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 4), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 4), (17, true, 4), (18, true, 4), (21, true, 4), (22, true, 4), (24, true, 18), (25, true, 8), (27, true, 22), (28, true, 11), (29, true, 148), (30, true, 11), (31, true, 11), (32, true, 22), (33, true, 44), (34, true, 18), (36, true, 22), (37, true, 22), (39, true, 4), (40, true, 22), (42, true, 4), (44, true, 4), (46, true, 4), (47, true, 4), (49, true, 26), (50, true, 11), (51, true, 11), (52, true, 11), (53, true, 11), (54, true, 11), (55, true, 11), (56, true, 11), (59, true, 22), (60, true, 33), (61, true, 22), (63, true, 4), (65, true, 4), (66, true, 4), (68, true, 4), (71, true, 26), (73, true, 4), (75, true, 4), (77, true, 4), (79, true, 26), (80, true, 2), (82, true, 2), (83, true, 4), (86, true, 26), (87, true, 4), (88, true, 12), (90, true, 14), (92, true, 26), (93, true, 4), (94, true, 7), (96, true, 18), (97, true, 22), (98, true, 22), (100, true, 22), (101, true, 22), (102, true, 22), (103, true, 22), (104, true, 66), (106, true, 18), (109, true, 22), (110, true, 11), (112, true, 44), (113, false, 66), (114, true, 22), (116, false, 148)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse137_subset r hr

end ProofLab.Erdos1011N41
