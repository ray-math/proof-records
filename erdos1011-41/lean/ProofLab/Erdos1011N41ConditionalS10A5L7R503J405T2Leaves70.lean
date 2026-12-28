import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse70
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse70)
    (cert := [(0, true, 18), (2, true, 14), (4, true, 18), (6, true, 14), (7, true, 3), (9, true, 14), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 4), (24, true, 4), (26, true, 14), (27, true, 14), (28, true, 14), (31, true, 4), (32, true, 2), (33, true, 2), (34, true, 4), (35, true, 4), (37, true, 7), (38, true, 66), (39, true, 11), (40, true, 10), (42, true, 16), (43, true, 7), (44, true, 8), (45, true, 11), (46, true, 2), (47, true, 4), (48, true, 1), (49, true, 9), (50, true, 7), (51, true, 4), (52, true, 7), (53, true, 7), (54, true, 7), (56, true, 14), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 2), (67, true, 2), (68, true, 4), (69, true, 4), (70, true, 2), (71, true, 2), (72, true, 4), (74, true, 14), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (85, true, 14), (86, true, 14), (87, true, 14), (89, true, 14), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 7), (97, true, 18), (98, true, 18), (99, true, 18), (100, true, 4), (101, true, 18), (102, true, 18), (103, true, 18), (104, true, 18), (105, true, 14), (106, true, 4), (107, true, 28), (109, false, 66), (110, false, 16), (111, true, 14), (115, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse70_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse70)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 5), (25, true, 10), (29, true, 10), (30, true, 10), (36, true, 10), (37, true, 5), (39, true, 6), (40, true, 6), (41, true, 3), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 10), (50, true, 5), (52, true, 6), (53, true, 3), (54, true, 6), (55, true, 1), (56, true, 11), (60, true, 10), (62, true, 10), (73, true, 10), (84, true, 10), (86, true, 10), (88, true, 10), (90, true, 10), (96, true, 5), (98, true, 10), (101, true, 10), (102, true, 10), (104, true, 10), (108, false, 10), (111, true, 10), (114, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse70_subset r hr

end ProofLab.Erdos1011N41
