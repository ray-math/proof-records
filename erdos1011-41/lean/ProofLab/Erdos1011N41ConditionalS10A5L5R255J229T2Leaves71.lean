import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse71
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse71)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 25), (10, true, 15), (11, true, 15), (12, true, 15), (13, true, 25), (14, true, 25), (15, true, 220), (16, true, 30), (17, true, 320), (18, true, 320), (19, true, 25), (20, true, 70), (22, true, 25), (23, true, 25), (26, true, 15), (27, true, 15), (28, true, 15), (30, true, 15), (31, true, 10), (33, true, 20), (34, true, 5), (35, true, 5), (36, true, 20), (37, true, 25), (38, true, 15), (39, true, 10), (40, true, 18), (41, true, 18), (42, true, 9), (43, true, 18), (44, true, 18), (45, true, 9), (46, true, 3), (47, true, 33), (48, true, 15), (49, true, 15), (50, true, 15), (52, true, 30), (53, true, 25), (55, true, 25), (57, true, 25), (59, true, 25), (62, true, 25), (64, true, 25), (66, true, 25), (68, true, 25), (71, true, 25), (72, true, 25), (75, true, 10), (76, true, 5), (77, true, 250), (78, true, 250), (79, true, 30), (80, true, 100), (81, true, 100), (82, true, 295), (83, false, 220), (85, true, 670), (89, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse71_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse71)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 8), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 8), (14, true, 8), (15, true, 22), (16, true, 10), (17, true, 32), (18, true, 24), (19, true, 8), (21, true, 10), (22, true, 8), (24, true, 8), (25, true, 70), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 8), (32, true, 8), (35, true, 8), (37, true, 8), (38, true, 2), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 3), (43, true, 5), (44, true, 5), (45, true, 5), (47, true, 10), (48, true, 6), (49, true, 6), (50, true, 3), (51, true, 1), (52, true, 11), (54, true, 8), (56, true, 8), (58, true, 8), (60, true, 4), (61, true, 4), (63, true, 8), (65, true, 8), (67, true, 8), (69, true, 8), (70, true, 8), (73, true, 6), (74, true, 2), (75, true, 3), (76, true, 2), (77, true, 32), (78, true, 32), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 24), (83, false, 22), (85, true, 66), (89, true, 10), (92, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse71_subset r hr

end ProofLab.Erdos1011N41
