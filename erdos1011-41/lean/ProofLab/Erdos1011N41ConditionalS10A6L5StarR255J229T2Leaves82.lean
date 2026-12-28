import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse82
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf164 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse82)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 11), (4, true, 42), (5, true, 50), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 6), (14, true, 2), (15, true, 21), (16, true, 21), (17, true, 8), (18, true, 21), (19, true, 4), (20, true, 4), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 42), (27, true, 8), (28, true, 50), (29, true, 50), (30, true, 50), (31, true, 50), (32, true, 50), (33, true, 50), (34, true, 21), (35, true, 8), (36, true, 21), (37, true, 21), (39, true, 162), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 268), (45, true, 8), (46, true, 8), (48, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 42), (57, true, 42), (58, true, 6), (59, true, 2), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 50), (68, true, 8), (69, true, 8), (70, true, 21), (71, true, 26), (72, true, 16), (73, true, 8), (74, true, 21), (75, true, 29), (76, true, 13), (77, true, 8), (78, true, 39), (79, true, 3), (80, true, 29), (81, true, 21), (82, true, 13), (83, true, 42), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 50), (92, true, 8), (93, true, 50), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 50), (99, true, 8), (100, true, 8), (101, true, 2), (102, true, 48), (103, true, 8), (104, true, 50), (105, true, 42), (106, true, 21), (107, true, 42), (108, true, 8), (109, true, 50), (110, true, 50), (111, true, 50), (112, true, 50), (113, true, 50), (114, true, 42), (115, true, 8), (121, true, 50), (122, false, 162), (123, true, 84), (124, false, 268), (126, true, 300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse82_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf165 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse82)
    (cert := [(6, true, 1), (38, true, 1), (44, true, 2), (47, true, 1), (49, true, 1), (56, true, 1), (116, true, 1), (119, false, 1), (120, false, 1), (123, true, 1), (124, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse82_subset r hr

end ProofLab.Erdos1011N41
