import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse4
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse4)
    (cert := [(0, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 24), (12, true, 6), (14, true, 20), (15, true, 20), (16, true, 10), (18, true, 20), (19, true, 10), (21, true, 6), (22, true, 6), (24, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 12), (30, true, 18), (31, true, 30), (32, true, 20), (33, true, 210), (35, true, 20), (36, true, 10), (38, true, 60), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 6), (45, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (52, true, 36), (54, true, 12), (55, true, 22), (56, true, 16), (57, true, 22), (58, true, 22), (59, true, 6), (60, true, 12), (61, true, 32), (63, true, 20), (64, true, 50), (65, true, 40), (67, true, 6), (69, true, 6), (70, true, 6), (72, true, 6), (75, true, 36), (76, true, 6), (78, true, 6), (80, true, 6), (82, true, 36), (84, true, 6), (86, true, 6), (88, true, 36), (90, true, 6), (92, true, 6), (93, true, 30), (95, true, 36), (97, true, 5), (98, true, 6), (99, true, 4), (100, true, 24), (101, true, 30), (102, true, 30), (104, true, 30), (106, true, 30), (107, true, 30), (108, true, 30), (109, false, 10), (110, false, 80), (112, true, 30), (113, true, 30), (114, true, 60), (115, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse4)
    (cert := [(0, true, 330), (1, true, 330), (2, true, 330), (3, true, 330), (6, true, 330), (7, true, 330), (8, true, 330), (9, true, 330), (10, true, 330), (11, true, 330), (13, true, 30), (14, true, 220), (15, true, 220), (17, true, 110), (18, true, 220), (19, true, 110), (20, true, 30), (22, true, 30), (23, true, 30), (25, true, 30), (27, true, 30), (29, true, 60), (30, true, 300), (31, true, 330), (32, true, 220), (34, true, 330), (35, true, 220), (37, true, 110), (38, true, 660), (39, true, 300), (40, true, 330), (41, true, 330), (43, true, 30), (44, true, 2430), (46, true, 30), (48, true, 30), (49, true, 30), (51, true, 30), (53, true, 360), (54, true, 242), (55, true, 242), (56, true, 66), (57, true, 132), (58, true, 22), (59, true, 396), (60, true, 132), (61, true, 462), (62, true, 110), (64, true, 550), (65, true, 440), (66, true, 30), (68, true, 30), (70, true, 30), (71, true, 30), (73, true, 180), (74, true, 180), (77, true, 30), (79, true, 30), (81, true, 30), (83, true, 360), (85, true, 30), (87, true, 30), (89, true, 360), (91, true, 30), (94, true, 360), (96, true, 360), (97, true, 55), (98, true, 30), (99, true, 80), (101, true, 330), (103, true, 330), (104, true, 330), (105, true, 330), (106, true, 330), (107, true, 300), (108, true, 330), (109, false, 110), (110, false, 880), (112, true, 300), (113, true, 330), (114, true, 660), (115, true, 330), (116, false, 2430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse4_subset r hr

end ProofLab.Erdos1011N41
