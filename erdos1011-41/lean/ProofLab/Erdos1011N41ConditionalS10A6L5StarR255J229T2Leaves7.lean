import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse7
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse7)
    (cert := [(0, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (11, true, 30), (12, true, 30), (14, true, 20), (15, true, 20), (16, true, 10), (18, true, 20), (19, true, 10), (25, true, 30), (27, true, 30), (28, true, 20), (29, true, 30), (30, true, 20), (31, true, 10), (33, true, 60), (34, true, 30), (35, true, 30), (36, true, 180), (44, true, 30), (46, true, 12), (47, true, 22), (48, true, 16), (49, true, 22), (50, true, 22), (51, true, 6), (52, true, 12), (53, true, 32), (55, true, 20), (56, true, 50), (57, true, 40), (64, true, 30), (68, true, 30), (72, true, 30), (75, true, 30), (77, true, 30), (79, true, 5), (81, true, 10), (82, true, 30), (83, true, 30), (84, true, 30), (85, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, false, 10), (91, false, 80), (92, true, 60), (94, true, 30), (95, true, 30), (96, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse7)
    (cert := [(0, true, 330), (1, true, 330), (2, true, 330), (3, true, 330), (5, true, 330), (6, true, 330), (7, true, 330), (8, true, 330), (10, true, 330), (11, true, 330), (13, true, 30), (14, true, 220), (15, true, 220), (17, true, 110), (18, true, 220), (19, true, 110), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 30), (24, true, 30), (25, true, 60), (26, true, 300), (27, true, 300), (28, true, 220), (29, true, 330), (30, true, 220), (32, true, 110), (33, true, 660), (34, true, 330), (35, true, 330), (37, true, 330), (38, true, 30), (39, true, 2430), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 30), (45, true, 360), (46, true, 242), (47, true, 242), (48, true, 66), (49, true, 132), (50, true, 22), (51, true, 396), (52, true, 132), (53, true, 462), (54, true, 110), (56, true, 550), (57, true, 440), (58, true, 30), (59, true, 30), (60, true, 30), (61, true, 30), (62, true, 180), (63, true, 180), (65, true, 30), (66, true, 30), (67, true, 30), (69, true, 360), (70, true, 30), (71, true, 30), (73, true, 360), (74, true, 30), (76, true, 360), (78, true, 360), (79, true, 55), (80, true, 30), (81, true, 80), (82, true, 330), (83, true, 330), (85, true, 330), (86, true, 330), (87, true, 330), (88, true, 300), (89, true, 330), (90, false, 110), (91, false, 880), (92, true, 660), (94, true, 300), (95, true, 330), (96, true, 330), (97, false, 2430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse7_subset r hr

end ProofLab.Erdos1011N41
