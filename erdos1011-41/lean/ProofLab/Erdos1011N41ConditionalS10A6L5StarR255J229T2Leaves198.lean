import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse198
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf396 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse198)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (13, true, 10), (14, true, 15), (15, true, 15), (16, true, 15), (17, true, 10), (19, true, 10), (20, true, 10), (22, true, 10), (24, true, 10), (26, true, 20), (27, true, 20), (28, true, 70), (29, true, 15), (30, true, 170), (32, true, 15), (33, true, 15), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 10), (38, true, 120), (40, true, 10), (42, true, 10), (44, true, 10), (45, true, 10), (47, true, 40), (48, true, 18), (49, true, 18), (50, true, 9), (51, true, 15), (52, true, 15), (53, true, 15), (55, true, 30), (56, true, 18), (57, true, 18), (58, true, 9), (59, true, 3), (60, true, 33), (62, true, 10), (64, true, 10), (65, true, 10), (67, true, 10), (68, true, 40), (70, true, 10), (72, true, 10), (73, true, 10), (75, true, 40), (77, true, 10), (78, true, 10), (80, true, 40), (81, true, 10), (82, true, 40), (83, true, 40), (85, true, 10), (86, true, 5), (87, true, 30), (88, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 20), (94, true, 30), (96, true, 30), (97, true, 30), (98, false, 120), (99, false, 70), (101, false, 170), (102, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse198_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf397 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse198)
    (cert := [(0, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 20), (14, true, 35), (15, true, 35), (16, true, 35), (18, true, 20), (19, true, 20), (20, true, 10), (21, true, 10), (23, true, 20), (24, true, 20), (25, true, 60), (27, true, 30), (28, true, 580), (29, true, 35), (31, true, 70), (32, true, 35), (33, true, 35), (35, true, 70), (36, true, 70), (37, true, 20), (38, true, 240), (39, true, 20), (41, true, 20), (43, true, 20), (45, true, 20), (46, true, 90), (48, true, 42), (49, true, 42), (50, true, 21), (51, true, 42), (52, true, 42), (53, true, 21), (54, true, 7), (55, true, 77), (56, true, 35), (57, true, 35), (58, true, 35), (60, true, 70), (61, true, 20), (63, true, 20), (65, true, 20), (66, true, 20), (68, true, 90), (69, true, 20), (71, true, 20), (73, true, 20), (74, true, 90), (76, true, 20), (78, true, 20), (79, true, 90), (81, true, 20), (82, true, 90), (84, true, 90), (85, true, 20), (86, true, 15), (87, true, 50), (88, true, 70), (89, true, 70), (92, true, 70), (93, true, 70), (94, true, 70), (96, true, 70), (97, true, 70), (98, false, 240), (99, false, 580), (101, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse198_subset r hr

end ProofLab.Erdos1011N41
