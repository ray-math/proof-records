import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse6
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse6)
    (cert := [(0, true, 212), (4, true, 10), (5, true, 60), (6, true, 152), (7, true, 60), (10, true, 172), (11, true, 91), (14, true, 212), (15, true, 152), (16, true, 192), (18, true, 81), (19, true, 81), (20, true, 32), (21, true, 8), (22, true, 152), (23, true, 91), (24, true, 81), (25, true, 81), (26, true, 112), (27, true, 131), (28, true, 40), (29, true, 40), (30, true, 40), (31, true, 40), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 40), (36, true, 40), (37, true, 162), (38, true, 40), (39, true, 20), (43, true, 40), (44, true, 40), (45, true, 8), (46, true, 32), (47, true, 4), (48, true, 81), (49, true, 128), (50, true, 81), (51, true, 131), (52, true, 112), (53, true, 172), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 40), (58, true, 162), (59, true, 88), (60, true, 19), (61, true, 19), (62, true, 124), (63, true, 172), (64, true, 40), (65, true, 40), (66, true, 40), (67, true, 40), (68, true, 40), (69, true, 40), (70, true, 40), (71, true, 8), (72, true, 32), (73, true, 40), (74, true, 40), (75, true, 40), (76, true, 40), (77, true, 40), (78, true, 40), (79, true, 40), (80, true, 8), (81, true, 32), (82, true, 40), (83, true, 14), (84, true, 26), (85, true, 24), (86, true, 16), (87, true, 40), (88, true, 40), (89, true, 81), (90, true, 212), (91, true, 212), (92, true, 50), (93, true, 232), (94, true, 232), (95, true, 212), (96, true, 252), (97, true, 232), (98, true, 172), (99, true, 40), (100, true, 10), (102, false, 40), (103, false, 4), (104, false, 128), (105, true, 172), (106, true, 88), (107, true, 172), (108, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse6)
    (cert := [(0, true, 3), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 2), (8, true, 1), (9, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 3), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (22, true, 1), (23, true, 2), (24, true, 1), (25, true, 1), (26, true, 2), (27, true, 1), (37, true, 2), (40, true, 3), (41, true, 2), (42, true, 3), (48, true, 1), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 3), (58, true, 2), (62, true, 2), (63, true, 3), (89, true, 1), (90, true, 3), (91, true, 2), (93, true, 3), (94, true, 3), (95, true, 2), (96, true, 2), (97, true, 3), (98, true, 3), (101, true, 1), (105, true, 3), (107, true, 3), (108, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse6_subset r hr

end ProofLab.Erdos1011N41
