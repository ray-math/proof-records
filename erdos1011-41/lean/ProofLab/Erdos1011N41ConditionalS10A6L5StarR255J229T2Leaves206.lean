import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse206
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf412 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse206)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 4), (16, true, 1), (17, true, 1), (18, true, 1), (29, true, 2), (33, true, 6), (34, true, 1), (36, true, 1), (37, true, 1), (43, true, 4), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 6), (55, true, 2), (58, true, 1), (59, true, 6), (60, true, 1), (62, true, 2), (63, true, 6), (64, true, 6), (66, true, 1), (67, true, 2), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 2), (76, true, 6), (77, true, 6), (83, true, 2), (90, true, 2), (96, true, 2), (101, true, 2), (104, true, 2), (109, true, 1), (110, true, 4), (111, true, 4), (112, true, 6), (113, true, 6), (114, true, 6), (115, true, 6), (116, true, 6), (117, true, 6), (118, true, 6), (122, true, 4), (124, true, 1), (129, true, 2), (130, true, 2), (131, true, 8), (132, true, 6), (134, true, 6), (135, true, 12), (136, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse206_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf413 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse206)
    (cert := [(3, true, 60), (4, true, 55), (7, true, 80), (8, true, 15), (9, true, 80), (10, true, 55), (11, true, 75), (12, true, 80), (14, true, 25), (15, true, 20), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 35), (20, true, 10), (21, true, 45), (22, true, 10), (23, true, 35), (24, true, 45), (25, true, 45), (26, true, 80), (27, true, 25), (28, true, 20), (30, true, 5), (31, true, 5), (32, true, 350), (34, true, 40), (35, true, 870), (36, true, 40), (37, true, 40), (38, true, 25), (39, true, 80), (40, true, 80), (41, true, 80), (42, true, 5), (44, true, 45), (45, true, 80), (50, true, 45), (51, true, 45), (52, true, 45), (53, true, 45), (54, true, 125), (56, true, 5), (57, true, 5), (60, true, 48), (61, true, 48), (62, true, 24), (65, true, 48), (66, true, 48), (67, true, 24), (68, true, 8), (69, true, 88), (72, true, 40), (73, true, 40), (74, true, 40), (75, true, 80), (78, true, 45), (79, true, 45), (80, true, 45), (81, true, 45), (82, true, 125), (84, true, 5), (85, true, 5), (86, true, 45), (87, true, 45), (88, true, 45), (89, true, 125), (91, true, 5), (92, true, 5), (93, true, 45), (94, true, 45), (95, true, 125), (97, true, 5), (98, true, 5), (99, true, 45), (100, true, 125), (102, true, 5), (103, true, 125), (105, true, 5), (106, true, 5), (107, true, 5), (108, true, 35), (110, true, 80), (111, true, 80), (114, true, 80), (115, true, 65), (116, true, 80), (117, true, 80), (118, true, 80), (119, true, 80), (121, true, 105), (122, true, 5), (123, true, 80), (128, true, 160), (129, false, 350), (130, false, 870)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse206_subset r hr

end ProofLab.Erdos1011N41
