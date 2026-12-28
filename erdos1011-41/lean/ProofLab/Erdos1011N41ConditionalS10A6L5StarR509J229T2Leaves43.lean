import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse43
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse43)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 5), (10, true, 10), (11, true, 5), (12, true, 5), (13, true, 5), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 50), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 6), (26, true, 3), (27, true, 6), (28, true, 10), (29, true, 10), (31, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (39, true, 10), (40, true, 20), (42, true, 5), (43, true, 5), (45, true, 5), (46, true, 5), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 10), (51, true, 1), (52, true, 11), (54, true, 5), (55, true, 5), (58, true, 5), (59, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 10), (65, true, 10), (66, true, 5), (67, true, 10), (68, true, 10), (69, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (77, true, 10), (78, false, 5), (79, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse43_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(856, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse43)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (16, true, 5), (17, true, 5), (19, true, 50), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 6), (26, true, 3), (27, true, 6), (28, true, 10), (30, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (37, true, 5), (38, true, 5), (39, true, 10), (41, true, 20), (42, true, 5), (43, true, 5), (44, true, 5), (46, true, 5), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 10), (51, true, 1), (52, true, 11), (53, true, 5), (56, true, 5), (57, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 10), (66, true, 10), (67, true, 5), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (77, true, 10), (78, false, 5), (80, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse43_subset r hr

end ProofLab.Erdos1011N41
