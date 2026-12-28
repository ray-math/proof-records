import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse114
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf228 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse114)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (5, true, 30), (6, true, 30), (9, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 30), (17, true, 30), (18, true, 30), (20, true, 20), (21, true, 20), (22, true, 10), (23, true, 20), (24, true, 10), (30, true, 30), (33, true, 20), (34, true, 130), (35, true, 10), (36, true, 20), (37, true, 10), (38, true, 30), (39, true, 180), (47, true, 30), (49, true, 22), (50, true, 14), (51, true, 14), (52, true, 50), (53, true, 40), (54, true, 22), (56, true, 28), (57, true, 12), (58, true, 22), (59, true, 8), (60, true, 22), (67, true, 30), (71, true, 30), (75, true, 30), (78, true, 30), (80, true, 30), (82, true, 5), (84, true, 10), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 30), (96, true, 30), (97, false, 150), (98, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse114_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf229 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse114)
    (cert := [(0, true, 22), (3, true, 22), (4, true, 1), (5, true, 21), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 11), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (16, true, 22), (17, true, 22), (19, true, 1), (20, true, 11), (21, true, 11), (23, true, 11), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (31, true, 5), (32, true, 18), (33, true, 11), (34, true, 76), (36, true, 11), (38, true, 22), (40, true, 22), (41, true, 1), (42, true, 147), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 23), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 33), (53, true, 22), (54, true, 11), (55, true, 11), (56, true, 11), (58, true, 22), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 20), (66, true, 3), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 23), (73, true, 1), (74, true, 1), (76, true, 23), (77, true, 1), (79, true, 23), (81, true, 23), (83, true, 1), (84, true, 10), (85, true, 22), (86, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 21), (93, true, 21), (96, true, 22), (97, false, 87), (98, true, 22), (99, false, 147)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse114_subset r hr

end ProofLab.Erdos1011N41
