import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse116
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf232 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse116)
    (cert := [(0, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (28, true, 1), (29, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 1), (37, true, 2), (44, true, 1), (45, true, 1), (46, true, 21), (49, true, 3), (52, true, 3), (54, true, 2), (56, true, 3), (58, true, 2), (64, true, 2), (69, true, 2), (72, true, 1), (74, true, 1), (77, true, 2), (80, true, 2), (82, true, 1), (83, true, 1), (84, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (92, true, 1), (94, true, 1), (96, false, 2), (97, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse116_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf233 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse116)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 3), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 1), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 5), (29, true, 2), (30, true, 9), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 15), (38, true, 1), (39, true, 27), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (45, true, 7), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 3), (57, true, 6), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 7), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 7), (70, true, 1), (71, true, 1), (73, true, 7), (75, true, 1), (76, true, 7), (78, true, 2), (79, true, 5), (81, true, 1), (82, true, 2), (85, true, 6), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 5), (90, true, 6), (91, true, 6), (92, true, 6), (94, true, 12), (96, false, 15), (98, false, 9), (99, false, 27), (101, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse116_subset r hr

end ProofLab.Erdos1011N41
