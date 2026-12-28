import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse168
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf336 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse168)
    (cert := [(1, true, 70), (2, true, 50), (3, true, 70), (4, true, 70), (5, true, 20), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 20), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 20), (17, true, 10), (18, true, 10), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 60), (23, true, 30), (30, true, 560), (31, true, 35), (32, true, 70), (33, true, 35), (34, true, 35), (36, true, 70), (37, true, 260), (38, true, 20), (39, true, 70), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 90), (48, true, 42), (49, true, 42), (50, true, 21), (51, true, 42), (52, true, 42), (53, true, 21), (54, true, 7), (55, true, 77), (56, true, 35), (57, true, 35), (58, true, 35), (59, true, 70), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 90), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 90), (69, true, 20), (70, true, 20), (71, true, 90), (73, true, 20), (74, true, 90), (76, true, 90), (77, true, 20), (78, true, 15), (79, true, 70), (81, true, 70), (82, true, 50), (83, true, 70), (84, true, 70), (85, true, 70), (86, true, 70), (88, true, 70), (90, false, 260), (93, false, 560), (94, true, 70), (97, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse168_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf337 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse168)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (6, true, 10), (8, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (22, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 5), (33, true, 5), (34, true, 5), (35, true, 10), (36, true, 10), (37, true, 20), (40, true, 10), (41, true, 10), (47, true, 10), (48, true, 6), (49, true, 6), (50, true, 3), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 1), (55, true, 11), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 10), (64, true, 10), (68, true, 10), (72, true, 10), (75, true, 10), (76, true, 10), (78, true, 5), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (88, true, 20), (90, false, 20), (93, false, 10), (95, true, 20), (96, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse168_subset r hr

end ProofLab.Erdos1011N41
