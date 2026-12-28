import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse159
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf318 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse159)
    (cert := [(0, true, 5), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 3), (8, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 1), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 5), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 6), (31, true, 6), (33, true, 6), (34, true, 51), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 7), (41, true, 3), (43, true, 6), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (51, true, 3), (56, true, 6), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 7), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 5), (66, true, 2), (67, true, 1), (68, true, 1), (70, true, 7), (71, true, 1), (72, true, 7), (73, true, 7), (74, true, 1), (75, true, 2), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 12), (85, true, 6), (87, false, 51), (88, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse159_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf319 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse159)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (25, true, 2), (27, true, 1), (28, true, 1), (29, true, 1), (32, true, 4), (33, true, 2), (34, true, 10), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 3), (50, true, 2), (52, true, 1), (53, true, 1), (54, true, 4), (55, true, 2), (61, true, 2), (66, true, 2), (69, true, 2), (72, true, 2), (73, true, 2), (75, true, 1), (76, true, 2), (77, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (85, true, 6), (87, false, 10), (88, true, 3), (89, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse159_subset r hr

end ProofLab.Erdos1011N41
