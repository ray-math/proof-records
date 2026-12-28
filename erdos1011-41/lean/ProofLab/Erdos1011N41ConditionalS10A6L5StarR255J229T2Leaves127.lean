import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse127
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf254 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse127)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 20), (12, true, 35), (13, true, 35), (14, true, 35), (15, true, 20), (16, true, 20), (17, true, 10), (18, true, 10), (19, true, 20), (20, true, 20), (21, true, 40), (22, true, 50), (23, true, 70), (24, true, 35), (25, true, 190), (27, true, 35), (28, true, 35), (29, true, 70), (30, true, 70), (31, true, 20), (32, true, 630), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 90), (38, true, 42), (39, true, 42), (40, true, 21), (41, true, 35), (42, true, 35), (43, true, 35), (44, true, 70), (45, true, 42), (46, true, 42), (47, true, 21), (48, true, 7), (49, true, 77), (51, true, 20), (53, true, 20), (54, true, 20), (56, true, 20), (59, true, 90), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 90), (65, true, 20), (66, true, 20), (67, true, 90), (68, true, 20), (69, true, 90), (70, true, 90), (71, true, 20), (72, true, 15), (73, true, 70), (74, true, 70), (75, true, 70), (76, true, 70), (77, true, 50), (78, true, 70), (81, true, 70), (83, true, 70), (84, false, 630), (85, true, 70), (86, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse127_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf255 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse127)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 110), (3, true, 110), (4, true, 110), (5, true, 110), (6, true, 110), (7, true, 110), (8, true, 110), (9, true, 110), (10, true, 110), (11, true, 10), (12, true, 55), (13, true, 55), (14, true, 55), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 20), (22, true, 100), (23, true, 110), (24, true, 55), (26, true, 100), (27, true, 55), (28, true, 55), (29, true, 110), (30, true, 110), (31, true, 10), (32, true, 810), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 120), (38, true, 66), (39, true, 66), (40, true, 33), (41, true, 55), (42, true, 55), (43, true, 55), (44, true, 110), (45, true, 66), (46, true, 66), (47, true, 33), (48, true, 11), (49, true, 121), (50, true, 10), (52, true, 10), (54, true, 10), (55, true, 10), (57, true, 60), (58, true, 60), (60, true, 10), (61, true, 10), (62, true, 10), (64, true, 120), (65, true, 10), (66, true, 10), (67, true, 120), (68, true, 10), (69, true, 120), (70, true, 120), (71, true, 10), (72, true, 45), (73, true, 110), (74, true, 110), (75, true, 110), (76, true, 110), (77, true, 100), (78, true, 110), (81, true, 110), (83, true, 110), (84, false, 810), (85, true, 110), (86, true, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse127_subset r hr

end ProofLab.Erdos1011N41
