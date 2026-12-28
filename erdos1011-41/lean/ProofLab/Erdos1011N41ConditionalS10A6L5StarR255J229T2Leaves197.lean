import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse197
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf394 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse197)
    (cert := [(1, true, 30), (2, true, 30), (3, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 10), (15, true, 15), (16, true, 15), (17, true, 15), (19, true, 10), (20, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 30), (27, true, 15), (28, true, 260), (29, true, 15), (30, true, 15), (32, true, 30), (34, true, 30), (35, true, 30), (36, true, 10), (37, true, 100), (38, true, 10), (39, true, 10), (41, true, 10), (42, true, 10), (43, true, 40), (44, true, 18), (45, true, 18), (46, true, 9), (47, true, 18), (48, true, 18), (49, true, 9), (50, true, 3), (51, true, 33), (52, true, 15), (53, true, 15), (54, true, 15), (55, true, 30), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 30), (62, true, 10), (63, true, 10), (65, true, 10), (66, true, 40), (67, true, 10), (68, true, 10), (69, true, 40), (70, true, 10), (72, true, 40), (73, true, 40), (74, true, 10), (75, true, 5), (77, true, 20), (78, true, 30), (79, true, 30), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 30), (84, true, 30), (86, true, 30), (87, true, 30), (88, false, 100), (91, false, 260), (94, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse197_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf395 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse197)
    (cert := [(0, true, 30), (2, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (14, true, 10), (15, true, 15), (16, true, 15), (17, true, 15), (18, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 30), (27, true, 15), (28, true, 270), (29, true, 15), (30, true, 15), (31, true, 30), (32, true, 30), (33, true, 30), (35, true, 30), (36, true, 10), (37, true, 90), (38, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (43, true, 40), (44, true, 18), (45, true, 18), (46, true, 9), (47, true, 18), (48, true, 18), (49, true, 9), (50, true, 3), (51, true, 33), (52, true, 15), (53, true, 15), (54, true, 15), (55, true, 30), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 40), (62, true, 10), (64, true, 10), (65, true, 10), (66, true, 40), (67, true, 10), (68, true, 10), (69, true, 40), (70, true, 10), (71, true, 10), (72, true, 30), (73, true, 40), (74, true, 10), (75, true, 5), (76, true, 30), (77, true, 30), (80, true, 30), (81, true, 20), (82, true, 30), (83, true, 30), (86, true, 60), (87, true, 30), (88, false, 90), (91, false, 270), (93, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse197_subset r hr

end ProofLab.Erdos1011N41
