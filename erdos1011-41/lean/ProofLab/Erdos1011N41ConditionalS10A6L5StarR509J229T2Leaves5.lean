import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse5
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse5)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (12, true, 5), (13, true, 5), (14, true, 10), (16, true, 5), (17, true, 5), (20, true, 5), (21, true, 6), (22, true, 3), (23, true, 6), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 10), (29, true, 10), (31, true, 10), (32, true, 65), (34, true, 10), (35, true, 10), (37, true, 10), (38, true, 5), (39, true, 5), (42, true, 10), (44, true, 20), (45, true, 5), (47, true, 5), (49, true, 5), (51, true, 5), (52, true, 5), (53, true, 6), (54, true, 3), (55, true, 6), (56, true, 1), (57, true, 11), (58, true, 10), (59, true, 5), (62, true, 5), (64, true, 5), (66, true, 5), (67, true, 5), (70, true, 5), (71, true, 5), (72, true, 10), (74, true, 10), (75, true, 5), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 5), (82, true, 10), (83, true, 10), (89, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse5)
    (cert := [(0, true, 10), (1, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (15, true, 10), (16, true, 5), (18, true, 5), (19, true, 50), (20, true, 5), (21, true, 6), (22, true, 3), (23, true, 6), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (30, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (43, true, 20), (45, true, 5), (46, true, 5), (48, true, 5), (50, true, 5), (52, true, 5), (53, true, 6), (54, true, 3), (55, true, 6), (56, true, 1), (57, true, 11), (58, true, 10), (60, true, 5), (61, true, 5), (63, true, 5), (65, true, 5), (68, true, 5), (69, true, 5), (71, true, 5), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 5), (77, true, 10), (79, true, 10), (80, true, 10), (81, true, 5), (82, true, 5), (90, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse5_subset r hr

end ProofLab.Erdos1011N41
