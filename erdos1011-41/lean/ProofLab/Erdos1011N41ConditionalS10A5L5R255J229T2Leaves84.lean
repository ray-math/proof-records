import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse84
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse84)
    (cert := [(0, true, 50), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 40), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 40), (17, true, 50), (18, true, 50), (19, true, 50), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 90), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 10), (30, true, 10), (33, true, 10), (35, true, 10), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 3), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 10), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 1), (50, true, 11), (51, true, 10), (53, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (62, true, 10), (65, true, 10), (66, true, 10), (69, true, 10), (70, true, 10), (71, true, 5), (73, true, 50), (74, true, 50), (75, true, 40), (76, true, 40), (77, true, 40), (78, true, 40), (79, true, 50), (80, true, 50), (81, true, 50), (82, true, 90), (84, true, 100), (87, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse84)
    (cert := [(0, true, 400), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 310), (10, true, 40), (11, true, 45), (12, true, 45), (13, true, 45), (14, true, 40), (15, true, 40), (16, true, 360), (17, true, 400), (18, true, 400), (19, true, 400), (20, true, 40), (21, true, 40), (22, true, 40), (24, true, 90), (25, true, 45), (26, true, 45), (27, true, 45), (29, true, 40), (31, true, 30), (32, true, 10), (34, true, 40), (36, true, 40), (37, true, 40), (39, true, 54), (40, true, 54), (41, true, 27), (42, true, 45), (43, true, 45), (44, true, 45), (45, true, 90), (46, true, 54), (47, true, 54), (48, true, 27), (49, true, 9), (50, true, 99), (52, true, 40), (54, true, 20), (55, true, 20), (57, true, 40), (58, true, 40), (61, true, 40), (63, true, 40), (64, true, 40), (67, true, 30), (68, true, 10), (69, true, 40), (70, true, 40), (71, true, 20), (72, true, 25), (73, true, 400), (74, true, 400), (75, true, 310), (76, true, 310), (77, true, 310), (78, true, 360), (79, true, 400), (80, true, 400), (81, true, 400), (82, true, 760), (84, true, 800), (87, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse84_subset r hr

end ProofLab.Erdos1011N41
