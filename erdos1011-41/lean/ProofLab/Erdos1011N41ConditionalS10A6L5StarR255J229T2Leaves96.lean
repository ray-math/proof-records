import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse96
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf192 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse96)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 20), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 50), (22, true, 30), (23, true, 10), (24, true, 70), (25, true, 35), (26, true, 580), (27, true, 35), (28, true, 35), (30, true, 240), (34, true, 70), (35, true, 20), (36, true, 70), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 90), (42, true, 42), (43, true, 42), (44, true, 21), (45, true, 42), (46, true, 42), (47, true, 21), (48, true, 7), (49, true, 77), (50, true, 35), (51, true, 35), (52, true, 35), (53, true, 70), (54, true, 20), (55, true, 20), (56, true, 20), (57, true, 20), (58, true, 90), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 90), (63, true, 20), (64, true, 20), (65, true, 90), (66, true, 20), (67, true, 90), (68, true, 90), (69, true, 20), (70, true, 15), (71, true, 70), (72, true, 70), (73, true, 70), (74, true, 50), (75, true, 70), (76, true, 70), (81, true, 70), (82, true, 70), (83, false, 580), (84, false, 240), (85, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse96_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf193 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse96)
    (cert := [(6, true, 1), (7, true, 1), (26, true, 1), (29, true, 1), (31, true, 2), (32, true, 1), (33, true, 1), (77, true, 1), (78, false, 1), (79, false, 1), (83, false, 1), (84, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse96_subset r hr

end ProofLab.Erdos1011N41
