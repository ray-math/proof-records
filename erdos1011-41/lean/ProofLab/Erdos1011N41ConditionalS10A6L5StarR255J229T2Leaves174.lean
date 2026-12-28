import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse174
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf348 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse174)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (7, true, 2), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 4), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (30, true, 2), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 58), (40, true, 6), (41, true, 6), (43, true, 6), (49, true, 2), (50, true, 46), (51, true, 64), (55, true, 12), (56, true, 12), (59, true, 12), (60, true, 12), (67, true, 2), (71, true, 2), (74, true, 2), (76, true, 2), (77, true, 2), (80, true, 1), (81, true, 2), (84, true, 6), (85, true, 6), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 4), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 58), (94, true, 6), (96, true, 6), (97, true, 6), (98, true, 46), (99, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse174_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf349 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse174)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 1), (18, true, 2), (19, true, 2), (21, true, 2), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 4), (29, true, 1), (31, true, 31), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 4), (38, true, 8), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 1), (43, true, 4), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 5), (50, true, 2), (52, true, 6), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 6), (61, true, 4), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 5), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 5), (72, true, 1), (73, true, 1), (74, true, 5), (75, true, 1), (76, true, 5), (78, true, 1), (79, true, 4), (82, true, 1), (83, true, 1), (84, true, 4), (85, true, 4), (89, true, 4), (90, true, 3), (91, true, 4), (92, true, 4), (93, true, 12), (94, true, 8), (96, true, 4), (97, true, 4), (98, true, 2), (100, false, 12), (101, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse174_subset r hr

end ProofLab.Erdos1011N41
