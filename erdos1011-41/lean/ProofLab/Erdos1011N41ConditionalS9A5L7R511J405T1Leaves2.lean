import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse2
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse2)
    (cert := [(0, true, 56), (1, true, 44), (2, true, 57), (3, true, 28), (4, true, 55), (5, true, 55), (6, true, 15), (7, true, 24), (8, true, 24), (9, true, 14), (10, true, 24), (11, true, 1), (12, true, 14), (14, true, 33), (15, true, 3), (16, true, 24), (17, true, 42), (18, true, 24), (19, true, 17), (20, true, 19), (23, true, 148), (24, true, 28), (25, true, 27), (26, true, 2), (27, true, 313), (28, true, 27), (29, true, 13), (31, true, 13), (32, true, 27), (33, true, 15), (34, true, 42), (35, true, 15), (36, true, 2), (38, true, 2), (39, true, 2), (40, true, 28), (41, true, 128), (42, true, 14), (43, true, 2), (44, true, 13), (45, true, 14), (46, true, 13), (47, true, 14), (48, true, 15), (49, true, 29), (50, true, 15), (51, true, 15), (52, true, 13), (53, true, 15), (54, true, 15), (55, true, 13), (56, true, 13), (57, true, 27), (58, true, 15), (60, true, 13), (62, true, 28), (63, true, 13), (64, true, 27), (65, true, 26), (66, true, 13), (67, true, 39), (69, true, 28), (71, true, 42), (72, true, 28), (74, true, 15), (75, true, 13), (76, true, 15), (78, true, 15), (79, true, 12), (80, true, 12), (81, true, 2), (82, true, 43), (83, true, 43), (84, true, 56), (85, true, 57), (86, true, 42), (87, true, 70), (88, true, 57), (89, true, 57), (90, true, 28), (91, true, 13), (92, true, 13), (93, true, 2), (95, true, 14), (97, false, 313), (98, false, 148), (99, false, 128), (100, true, 28), (101, true, 42), (102, false, 2), (103, true, 28)])
    (bcert := [(102, false, 12), (108, false, 12), (132, false, 12), (164, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse2)
    (cert := [(0, true, 76), (1, true, 36), (2, true, 38), (3, true, 44), (4, true, 68), (5, true, 52), (6, true, 12), (7, true, 24), (8, true, 24), (9, true, 8), (10, true, 24), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 28), (16, true, 24), (17, true, 52), (18, true, 24), (20, true, 36), (21, true, 60), (22, true, 52), (23, true, 80), (25, true, 8), (26, true, 16), (27, true, 152), (28, true, 8), (30, true, 32), (32, true, 8), (33, true, 16), (34, true, 24), (35, true, 32), (37, true, 16), (38, true, 16), (40, true, 44), (41, true, 240), (42, true, 8), (43, true, 16), (45, true, 8), (46, true, 32), (47, true, 8), (48, true, 16), (49, true, 24), (50, true, 32), (52, true, 16), (53, true, 16), (57, true, 8), (59, true, 16), (61, true, 30), (64, true, 8), (65, true, 32), (67, true, 20), (68, true, 16), (70, true, 24), (73, true, 32), (75, true, 16), (77, true, 16), (79, true, 12), (80, true, 12), (81, true, 3), (82, true, 60), (83, true, 76), (84, true, 76), (85, true, 84), (86, true, 84), (87, true, 68), (88, true, 68), (89, true, 84), (90, true, 44), (91, true, 16), (94, true, 16), (95, true, 8), (96, true, 14), (97, false, 152), (98, false, 80), (99, false, 240), (100, true, 44), (101, true, 52), (102, true, 112)])
    (bcert := [(102, false, 12), (108, false, 12), (132, false, 12), (164, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
