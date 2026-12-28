import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse77
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf154 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse77)
    (cert := [(0, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 50), (12, true, 30), (13, true, 30), (14, true, 30), (16, true, 50), (18, true, 50), (19, true, 60), (20, true, 640), (21, true, 640), (22, true, 190), (23, true, 50), (24, true, 390), (27, true, 50), (30, true, 50), (32, true, 30), (33, true, 30), (34, true, 30), (36, true, 10), (37, true, 40), (39, true, 50), (41, true, 50), (42, true, 10), (43, true, 40), (45, true, 20), (46, true, 20), (47, true, 10), (48, true, 36), (49, true, 36), (50, true, 18), (51, true, 30), (52, true, 30), (53, true, 30), (55, true, 60), (56, true, 36), (57, true, 36), (58, true, 18), (59, true, 6), (60, true, 66), (62, true, 50), (64, true, 50), (66, true, 50), (67, true, 50), (69, true, 50), (71, true, 50), (72, true, 50), (74, true, 50), (75, true, 50), (77, true, 50), (79, true, 25), (80, true, 5), (81, true, 60), (82, true, 60), (84, true, 190), (85, true, 200), (86, true, 450), (87, true, 450), (88, true, 640), (89, true, 1340), (91, false, 190), (94, false, 390)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse77_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf155 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse77)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 10), (17, true, 10), (19, true, 10), (21, true, 50), (22, true, 40), (23, true, 10), (25, true, 10), (26, true, 40), (28, true, 10), (29, true, 10), (31, true, 90), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 10), (38, true, 10), (40, true, 10), (42, true, 10), (44, true, 10), (48, true, 6), (49, true, 6), (50, true, 3), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 1), (55, true, 11), (56, true, 5), (57, true, 5), (58, true, 5), (60, true, 10), (61, true, 10), (63, true, 10), (65, true, 10), (67, true, 10), (68, true, 10), (70, true, 10), (73, true, 10), (74, true, 10), (76, true, 10), (78, true, 10), (79, true, 5), (82, true, 10), (83, true, 10), (84, true, 40), (85, true, 50), (87, true, 10), (88, true, 50), (89, true, 60), (91, false, 40), (94, true, 50), (97, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse77_subset r hr

end ProofLab.Erdos1011N41
