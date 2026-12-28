import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse0
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse0)
    (cert := [(0, true, 112), (1, true, 84), (3, true, 92), (4, true, 40), (6, true, 19), (7, true, 84), (8, true, 92), (9, true, 40), (10, true, 18), (11, true, 8), (12, true, 8), (13, true, 8), (15, true, 20), (17, true, 12), (18, true, 8), (20, true, 8), (21, true, 12), (23, true, 20), (24, true, 632), (25, true, 20), (26, true, 20), (27, true, 52), (28, true, 432), (29, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 40), (36, true, 20), (37, true, 72), (38, true, 32), (39, true, 20), (40, true, 72), (41, true, 72), (42, true, 403), (44, true, 334), (45, true, 1), (46, true, 20), (48, true, 71), (49, true, 1), (51, true, 1), (52, true, 1), (53, true, 20), (54, true, 21), (55, true, 20), (57, true, 91), (59, true, 71), (60, true, 91), (62, true, 91), (63, true, 19), (64, true, 19), (65, true, 20), (66, true, 39), (68, true, 71), (69, true, 20), (71, true, 19), (72, true, 20), (74, true, 19), (75, true, 20), (76, true, 24), (78, true, 39), (79, true, 40), (81, true, 39), (82, true, 91), (83, true, 71), (84, true, 91), (87, true, 91), (88, true, 1), (89, true, 3), (90, true, 4), (91, true, 6), (92, true, 40), (93, true, 72), (94, true, 111), (95, true, 92), (96, true, 111), (97, true, 60), (98, true, 41), (99, true, 93), (100, true, 20), (103, true, 52), (104, true, 19), (105, true, 1), (106, true, 20), (108, false, 432), (109, false, 632), (110, false, 334), (111, false, 403)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse0)
    (cert := [(0, true, 36), (1, true, 21), (2, true, 3), (4, true, 26), (5, true, 18), (6, true, 12), (7, true, 10), (8, true, 16), (9, true, 12), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 8), (15, true, 8), (16, true, 1), (17, true, 14), (18, true, 10), (19, true, 30), (20, true, 10), (21, true, 15), (22, true, 4), (24, true, 84), (26, true, 4), (28, true, 53), (30, true, 12), (33, true, 16), (34, true, 16), (35, true, 16), (37, true, 12), (39, true, 8), (40, true, 12), (41, true, 12), (43, true, 12), (44, true, 136), (47, true, 4), (50, true, 12), (53, true, 16), (54, true, 16), (56, true, 16), (58, true, 12), (59, true, 8), (60, true, 12), (61, true, 12), (67, true, 4), (70, true, 10), (73, true, 12), (76, true, 5), (77, true, 16), (79, true, 16), (80, true, 16), (82, true, 12), (83, true, 8), (85, true, 12), (86, true, 12), (88, true, 5), (90, true, 5), (92, true, 36), (93, true, 36), (94, true, 36), (95, true, 36), (96, true, 36), (97, true, 36), (98, true, 36), (99, true, 36), (100, true, 12), (101, true, 8), (102, true, 12), (106, true, 4), (107, true, 2), (108, false, 53), (109, false, 84), (110, false, 136), (111, true, 12), (112, false, 30), (113, false, 16)])
    (bcert := [(102, false, 5), (108, false, 5), (132, false, 5), (164, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
