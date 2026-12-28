import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse34
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse34)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (9, true, 30), (10, true, 12), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 30), (17, true, 30), (18, true, 42), (20, true, 16), (21, true, 16), (22, true, 2), (23, true, 16), (24, true, 2), (30, true, 30), (32, true, 16), (33, true, 110), (34, true, 2), (35, true, 16), (36, true, 2), (37, true, 30), (38, true, 192), (46, true, 30), (48, true, 14), (49, true, 14), (50, true, 18), (51, true, 46), (52, true, 32), (53, true, 8), (54, true, 14), (55, true, 24), (56, true, 26), (57, true, 6), (64, true, 30), (65, true, 12), (69, true, 18), (70, true, 12), (73, true, 30), (76, true, 30), (78, true, 30), (80, true, 1), (82, true, 14), (83, true, 30), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (97, false, 12), (98, false, 126), (100, true, 30), (102, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse34)
    (cert := [(0, true, 20), (3, true, 1), (4, true, 21), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 11), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (16, true, 22), (17, true, 22), (19, true, 1), (20, true, 11), (21, true, 11), (23, true, 11), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 5), (31, true, 18), (32, true, 11), (33, true, 76), (35, true, 11), (37, true, 22), (39, true, 22), (40, true, 1), (41, true, 147), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (47, true, 23), (48, true, 11), (49, true, 11), (50, true, 11), (51, true, 33), (52, true, 22), (53, true, 11), (54, true, 11), (55, true, 11), (56, true, 22), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 14), (63, true, 9), (66, true, 1), (67, true, 1), (68, true, 1), (70, true, 23), (71, true, 1), (72, true, 1), (74, true, 23), (75, true, 1), (77, true, 23), (79, true, 23), (81, true, 1), (82, true, 10), (83, true, 22), (84, true, 22), (85, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (98, false, 87), (100, true, 22), (102, true, 22), (103, false, 147)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse34_subset r hr

end ProofLab.Erdos1011N41
