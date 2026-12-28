import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse172
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf344 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse172)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (5, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 20), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 20), (18, true, 10), (19, true, 10), (20, true, 20), (21, true, 20), (22, true, 20), (24, true, 30), (25, true, 60), (31, true, 410), (32, true, 35), (33, true, 70), (34, true, 35), (35, true, 35), (37, true, 70), (38, true, 70), (39, true, 20), (40, true, 410), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 90), (46, true, 42), (47, true, 42), (48, true, 21), (49, true, 35), (50, true, 35), (51, true, 35), (53, true, 70), (54, true, 42), (55, true, 42), (56, true, 21), (57, true, 7), (58, true, 77), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 90), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 90), (69, true, 20), (70, true, 20), (72, true, 90), (73, true, 20), (74, true, 90), (75, true, 90), (76, true, 20), (77, true, 15), (79, true, 70), (81, true, 70), (82, true, 70), (83, true, 70), (84, true, 50), (85, true, 70), (87, true, 70), (89, true, 70), (90, false, 410), (91, false, 410), (93, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse172_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf345 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse172)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (14, true, 5), (15, true, 5), (16, true, 5), (23, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 30), (32, true, 5), (34, true, 5), (35, true, 5), (36, true, 10), (37, true, 10), (38, true, 10), (45, true, 10), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 1), (53, true, 11), (54, true, 5), (55, true, 5), (56, true, 5), (58, true, 10), (64, true, 10), (68, true, 10), (71, true, 10), (74, true, 10), (75, true, 10), (77, true, 5), (78, true, 10), (79, true, 10), (80, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (87, true, 20), (89, true, 10), (91, false, 30), (92, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse172_subset r hr

end ProofLab.Erdos1011N41
