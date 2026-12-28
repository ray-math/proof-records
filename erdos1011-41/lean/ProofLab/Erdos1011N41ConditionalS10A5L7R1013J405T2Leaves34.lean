import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse34
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse34)
    (cert := [(0, true, 240), (3, true, 190), (4, true, 50), (6, true, 190), (7, true, 190), (8, true, 190), (9, true, 95), (10, true, 95), (11, true, 50), (12, true, 248), (13, true, 37), (15, true, 95), (16, true, 95), (17, true, 140), (18, true, 145), (19, true, 50), (20, true, 50), (21, true, 40), (22, true, 10), (23, true, 30), (24, true, 20), (26, true, 50), (27, true, 50), (28, true, 50), (31, true, 50), (35, true, 190), (36, true, 190), (37, true, 190), (39, true, 10), (40, true, 40), (42, true, 50), (43, true, 10), (44, true, 40), (47, true, 50), (48, true, 190), (49, true, 95), (50, true, 190), (51, true, 95), (52, true, 153), (53, true, 132), (55, true, 50), (56, true, 50), (58, true, 50), (61, true, 50), (62, true, 8), (63, true, 66), (64, true, 103), (65, true, 21), (66, true, 8), (67, true, 55), (68, true, 5), (71, true, 185), (72, true, 50), (73, true, 20), (74, true, 30), (75, true, 50), (76, true, 40), (78, true, 10), (79, true, 50), (82, true, 50), (83, true, 50), (84, true, 50), (85, true, 50), (87, true, 10), (88, true, 40), (89, true, 50), (90, true, 50), (91, true, 50), (93, true, 50), (94, true, 50), (96, true, 50), (97, true, 50), (99, true, 20), (100, true, 30), (101, true, 50), (102, true, 50), (104, true, 50), (106, true, 95), (107, true, 240), (108, true, 240), (109, true, 50), (110, true, 240), (111, true, 240), (112, true, 240), (113, true, 240), (114, true, 240), (115, true, 190), (116, true, 50), (118, true, 190), (120, true, 55), (122, true, 380), (123, true, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse34)
    (cert := [(0, true, 48), (1, true, 38), (2, true, 29), (4, true, 48), (5, true, 38), (6, true, 38), (8, true, 38), (9, true, 19), (10, true, 19), (11, true, 10), (12, true, 19), (13, true, 19), (14, true, 19), (15, true, 19), (16, true, 19), (17, true, 29), (18, true, 28), (19, true, 10), (20, true, 10), (21, true, 10), (24, true, 10), (25, true, 10), (27, true, 10), (29, true, 4), (30, true, 6), (32, true, 2), (33, true, 8), (34, true, 38), (38, true, 38), (40, true, 8), (41, true, 2), (42, true, 10), (43, true, 6), (45, true, 4), (46, true, 8), (47, true, 2), (48, true, 38), (49, true, 19), (51, true, 19), (52, true, 29), (53, true, 28), (54, true, 38), (55, true, 10), (57, true, 10), (59, true, 10), (60, true, 8), (61, true, 2), (66, true, 38), (67, true, 12), (69, true, 1), (70, true, 1), (71, true, 36), (72, true, 10), (74, true, 10), (75, true, 10), (77, true, 10), (79, true, 2), (80, true, 8), (81, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 2), (93, true, 8), (95, true, 10), (96, true, 10), (97, true, 2), (98, true, 8), (99, true, 10), (101, true, 10), (103, true, 10), (105, true, 10), (106, true, 19), (107, true, 10), (108, true, 48), (109, true, 48), (110, true, 48), (111, true, 48), (112, true, 48), (113, true, 48), (114, true, 10), (115, true, 38), (116, true, 10), (117, true, 38), (118, true, 38), (120, true, 12), (121, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse34_subset r hr

end ProofLab.Erdos1011N41
