import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse13
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse13)
    (cert := [(0, true, 252), (1, true, 138), (2, true, 88), (3, true, 300), (4, true, 252), (7, true, 218), (8, true, 6), (9, true, 248), (11, true, 32), (12, true, 32), (13, true, 32), (14, true, 2), (15, true, 48), (16, true, 32), (18, true, 84), (19, true, 32), (20, true, 48), (21, true, 164), (24, true, 1460), (25, true, 82), (26, true, 84), (27, true, 84), (28, true, 2), (29, true, 2), (31, true, 84), (32, true, 646), (33, true, 84), (34, true, 166), (35, true, 166), (36, true, 84), (37, true, 84), (38, true, 494), (39, true, 82), (40, true, 84), (41, true, 2), (42, true, 2), (44, true, 84), (45, true, 84), (46, true, 166), (47, true, 166), (48, true, 84), (49, true, 82), (50, true, 46), (51, true, 84), (52, true, 8), (53, true, 8), (54, true, 2), (55, true, 2), (57, true, 84), (58, true, 84), (59, true, 166), (60, true, 166), (61, true, 84), (63, true, 16), (64, true, 16), (65, true, 7), (66, true, 252), (67, true, 252), (68, true, 252), (69, true, 252), (70, true, 206), (71, true, 252), (72, true, 252), (73, true, 252), (74, true, 84), (75, true, 84), (76, true, 2), (77, true, 82), (79, true, 38), (81, true, 84), (82, false, 1460), (83, false, 646), (84, true, 84), (85, false, 494), (86, false, 248), (87, true, 84)])
    (bcert := [(102, false, 16), (108, false, 16), (132, false, 16), (164, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse13)
    (cert := [(0, true, 54), (1, true, 22), (4, true, 34), (5, true, 4), (6, true, 30), (7, true, 38), (9, true, 50), (10, true, 6), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 4), (15, true, 18), (16, true, 12), (17, true, 34), (19, true, 12), (20, true, 18), (22, true, 50), (23, true, 42), (24, true, 170), (25, true, 20), (26, true, 30), (27, true, 24), (28, true, 4), (29, true, 2), (30, true, 2), (31, true, 24), (32, true, 34), (34, true, 20), (35, true, 20), (37, true, 30), (38, true, 94), (39, true, 20), (40, true, 24), (41, true, 4), (43, true, 4), (44, true, 24), (46, true, 20), (47, true, 20), (49, true, 20), (50, true, 18), (51, true, 24), (52, true, 6), (54, true, 4), (56, true, 4), (57, true, 24), (59, true, 20), (60, true, 20), (62, true, 6), (64, true, 6), (65, true, 3), (66, true, 34), (67, true, 54), (68, true, 54), (69, true, 54), (70, true, 36), (71, true, 34), (72, true, 34), (73, true, 54), (74, true, 30), (76, true, 4), (78, true, 20), (80, true, 12), (81, true, 30), (82, false, 170), (83, false, 34), (84, true, 30), (85, false, 94), (86, true, 92), (87, false, 34)])
    (bcert := [(102, false, 6), (108, false, 6), (132, false, 6), (164, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
