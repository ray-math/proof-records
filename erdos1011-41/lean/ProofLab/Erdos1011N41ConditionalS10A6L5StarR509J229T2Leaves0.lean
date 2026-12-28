import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Sparse0
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse0)
    (cert := [(2, true, 10), (3, true, 25), (4, true, 25), (5, true, 25), (6, true, 25), (7, true, 5), (9, true, 25), (10, true, 25), (11, true, 25), (14, true, 15), (15, true, 15), (16, true, 15), (17, true, 15), (19, true, 15), (20, true, 5), (21, true, 10), (22, true, 15), (23, true, 10), (24, true, 25), (25, true, 10), (26, true, 15), (27, true, 22), (28, true, 1), (29, true, 22), (30, true, 215), (33, true, 5), (34, true, 25), (35, true, 20), (37, true, 10), (38, true, 5), (39, true, 25), (41, true, 30), (43, true, 20), (44, true, 10), (45, true, 30), (48, true, 60), (50, true, 15), (51, true, 15), (52, true, 10), (53, true, 5), (55, true, 15), (57, true, 15), (58, true, 22), (59, true, 11), (60, true, 12), (62, true, 25), (63, true, 5), (64, true, 12), (65, true, 37), (66, true, 5), (68, true, 15), (70, true, 15), (71, true, 15), (73, true, 5), (74, true, 10), (76, true, 15), (77, true, 15), (79, true, 15), (80, true, 25), (81, true, 25), (82, true, 10), (83, true, 25), (84, true, 25), (85, true, 25), (86, true, 25), (87, true, 25), (88, true, 25), (89, true, 25), (90, false, 215)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R509J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509E15Rows ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (12, true, 10), (13, true, 10), (14, true, 5), (15, true, 5), (18, true, 10), (19, true, 5), (21, true, 5), (22, true, 5), (23, true, 6), (24, true, 3), (25, true, 6), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (31, true, 10), (32, true, 75), (34, true, 10), (36, true, 10), (40, true, 10), (42, true, 10), (43, true, 5), (44, true, 5), (46, true, 10), (47, true, 10), (49, true, 10), (50, true, 5), (51, true, 5), (54, true, 5), (56, true, 5), (57, true, 5), (58, true, 6), (59, true, 3), (60, true, 6), (61, true, 1), (62, true, 11), (65, true, 10), (67, true, 5), (69, true, 5), (72, true, 5), (73, true, 5), (75, true, 5), (78, true, 5), (79, true, 5), (80, true, 10), (81, true, 5), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (91, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R509J229t2_sparse0_subset r hr

end ProofLab.Erdos1011N41
