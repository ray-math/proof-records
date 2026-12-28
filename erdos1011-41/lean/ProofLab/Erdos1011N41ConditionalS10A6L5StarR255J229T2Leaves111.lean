import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse111
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf222 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse111)
    (cert := [(1, true, 30), (2, true, 30), (3, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (12, true, 10), (13, true, 15), (14, true, 15), (15, true, 15), (16, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 30), (24, true, 10), (26, true, 15), (27, true, 160), (28, true, 15), (29, true, 15), (30, true, 200), (32, true, 30), (33, true, 10), (34, true, 30), (35, true, 30), (37, true, 10), (39, true, 10), (41, true, 10), (42, true, 10), (44, true, 40), (45, true, 18), (46, true, 18), (47, true, 9), (48, true, 18), (49, true, 18), (50, true, 9), (51, true, 3), (52, true, 33), (53, true, 15), (54, true, 15), (55, true, 15), (56, true, 30), (58, true, 10), (59, true, 10), (61, true, 10), (62, true, 10), (64, true, 40), (65, true, 10), (68, true, 10), (69, true, 10), (71, true, 40), (72, true, 10), (73, true, 10), (74, true, 40), (75, true, 10), (77, true, 40), (79, true, 40), (80, true, 10), (81, true, 5), (82, true, 30), (83, true, 30), (84, true, 30), (86, true, 30), (87, true, 20), (88, true, 30), (89, true, 30), (90, true, 30), (94, true, 30), (95, false, 200), (100, false, 160), (102, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse111_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf223 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse111)
    (cert := [(0, true, 20), (1, true, 30), (2, true, 30), (4, true, 10), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 10), (13, true, 15), (14, true, 15), (15, true, 15), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 30), (23, true, 10), (25, true, 130), (26, true, 15), (27, true, 190), (28, true, 15), (29, true, 15), (30, true, 40), (31, true, 30), (32, true, 30), (33, true, 10), (36, true, 30), (38, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (43, true, 40), (45, true, 18), (46, true, 18), (47, true, 9), (48, true, 18), (49, true, 18), (50, true, 9), (51, true, 3), (52, true, 33), (53, true, 15), (54, true, 15), (55, true, 15), (56, true, 30), (57, true, 10), (59, true, 10), (60, true, 10), (62, true, 10), (63, true, 40), (66, true, 10), (67, true, 10), (69, true, 10), (70, true, 40), (72, true, 10), (73, true, 10), (74, true, 40), (75, true, 10), (76, true, 40), (78, true, 40), (80, true, 10), (81, true, 5), (82, true, 30), (83, true, 30), (85, true, 30), (86, true, 20), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (94, true, 30), (95, false, 40), (97, true, 30), (98, false, 130), (100, false, 190), (101, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse111_subset r hr

end ProofLab.Erdos1011N41
