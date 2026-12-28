import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse85
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse85)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (12, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (17, true, 5), (21, true, 5), (22, true, 50), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (29, true, 6), (30, true, 3), (31, true, 6), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 20), (40, true, 5), (41, true, 5), (42, true, 5), (44, true, 10), (46, true, 10), (47, true, 5), (48, true, 6), (49, true, 3), (50, true, 6), (55, true, 10), (58, true, 1), (60, true, 11), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (68, true, 5), (69, true, 10), (70, true, 10), (71, true, 5), (72, true, 10), (73, true, 10), (74, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (82, true, 10), (83, true, 15), (84, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse85_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse85)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (18, true, 6), (19, true, 4), (20, true, 10), (23, true, 10), (25, true, 20), (27, true, 10), (28, true, 30), (32, true, 10), (39, true, 10), (43, true, 10), (44, true, 10), (45, true, 30), (47, true, 10), (48, true, 2), (49, true, 18), (51, true, 4), (52, true, 6), (53, true, 6), (54, true, 8), (55, true, 12), (56, true, 6), (57, true, 10), (59, true, 20), (67, true, 5), (69, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (82, true, 10), (83, true, 50), (85, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse85_subset r hr

end ProofLab.Erdos1011N41
