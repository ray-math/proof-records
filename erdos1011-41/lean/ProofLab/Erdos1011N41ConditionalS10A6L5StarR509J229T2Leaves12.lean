import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse12
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse12)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 10), (19, true, 5), (20, true, 5), (21, true, 10), (23, true, 50), (24, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (31, true, 6), (32, true, 3), (33, true, 6), (34, true, 10), (35, true, 5), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 5), (40, true, 5), (41, true, 10), (49, true, 20), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (60, true, 6), (61, true, 3), (62, true, 6), (65, true, 10), (66, true, 1), (68, true, 11), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (77, true, 10), (78, true, 10), (79, true, 5), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (92, true, 5), (94, true, 10), (95, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse12)
    (cert := [(1, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 1), (12, true, 1), (13, true, 11), (16, true, 6), (17, true, 6), (19, true, 6), (22, true, 77), (24, true, 6), (25, true, 4), (27, true, 22), (29, true, 6), (30, true, 5), (32, true, 23), (35, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (58, true, 6), (59, true, 4), (61, true, 22), (63, true, 1), (64, true, 13), (67, true, 12), (76, true, 6), (85, true, 1), (92, true, 1), (96, false, 77)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse12_subset r hr

end ProofLab.Erdos1011N41
