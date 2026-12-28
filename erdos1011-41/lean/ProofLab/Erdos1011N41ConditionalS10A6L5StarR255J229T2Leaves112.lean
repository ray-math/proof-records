import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse112
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf224 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse112)
    (cert := [(1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 20), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 20), (19, true, 20), (20, true, 10), (21, true, 10), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 70), (31, true, 100), (32, true, 35), (33, true, 70), (34, true, 35), (35, true, 35), (36, true, 720), (38, true, 70), (39, true, 20), (40, true, 70), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 90), (46, true, 42), (47, true, 42), (48, true, 21), (49, true, 42), (50, true, 42), (51, true, 21), (52, true, 7), (53, true, 77), (54, true, 35), (55, true, 35), (56, true, 35), (57, true, 70), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (63, true, 90), (64, true, 20), (65, true, 20), (66, true, 20), (67, true, 90), (68, true, 20), (69, true, 20), (70, true, 90), (71, true, 20), (73, true, 90), (74, true, 90), (75, true, 20), (76, true, 15), (79, true, 70), (80, true, 70), (81, true, 70), (82, true, 70), (83, true, 50), (84, true, 70), (85, true, 70), (89, true, 70), (90, false, 720), (92, true, 70), (93, false, 100), (95, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse112_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf225 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse112)
    (cert := [(0, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (15, true, 5), (16, true, 5), (17, true, 5), (24, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 5), (34, true, 5), (35, true, 5), (36, true, 20), (37, true, 10), (38, true, 10), (40, true, 10), (45, true, 10), (46, true, 6), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 6), (51, true, 3), (52, true, 1), (53, true, 11), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 10), (62, true, 10), (67, true, 10), (70, true, 10), (72, true, 10), (74, true, 10), (76, true, 5), (77, true, 10), (78, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (89, true, 20), (90, false, 20), (92, true, 10), (93, false, 10), (94, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse112_subset r hr

end ProofLab.Erdos1011N41
