import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse72
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf144 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse72)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 40), (10, true, 45), (11, true, 45), (12, true, 45), (13, true, 40), (14, true, 40), (15, true, 310), (16, true, 90), (17, true, 400), (18, true, 360), (19, true, 40), (21, true, 90), (23, true, 40), (24, true, 40), (28, true, 90), (29, true, 45), (30, true, 45), (31, true, 45), (32, true, 10), (33, true, 30), (34, true, 30), (35, true, 10), (36, true, 40), (37, true, 40), (38, true, 20), (39, true, 20), (40, true, 54), (41, true, 54), (42, true, 27), (43, true, 45), (44, true, 45), (45, true, 45), (46, true, 90), (47, true, 54), (48, true, 54), (49, true, 27), (50, true, 9), (51, true, 99), (52, true, 40), (53, true, 40), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 40), (58, true, 40), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 5), (64, true, 400), (65, true, 400), (66, true, 90), (67, true, 90), (68, true, 90), (69, true, 360), (70, false, 310), (72, true, 850), (76, true, 90), (79, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse72_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf145 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse72)
    (cert := [(18, true, 1), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (69, true, 1), (72, true, 1), (74, false, 1), (76, true, 1), (78, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse72_subset r hr

end ProofLab.Erdos1011N41
