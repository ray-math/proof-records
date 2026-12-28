import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse10
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse10)
    (cert := [(0, true, 176), (1, true, 80), (2, true, 168), (3, true, 24), (5, true, 176), (6, true, 68), (7, true, 44), (8, true, 124), (9, true, 44), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 12), (14, true, 8), (15, true, 260), (17, true, 8), (19, true, 12), (20, true, 856), (21, true, 240), (22, true, 88), (24, true, 44), (25, true, 132), (26, true, 44), (27, true, 44), (28, true, 132), (29, true, 64), (31, true, 88), (32, true, 88), (34, true, 416), (35, true, 88), (37, true, 132), (38, true, 44), (39, true, 24), (40, true, 20), (41, true, 132), (43, true, 44), (44, true, 44), (45, true, 88), (47, true, 88), (49, true, 34), (50, true, 132), (51, true, 4), (53, true, 44), (54, true, 44), (55, true, 132), (57, true, 88), (58, true, 88), (60, true, 4), (63, true, 4), (64, true, 13), (65, true, 176), (66, true, 176), (67, true, 176), (68, true, 176), (69, true, 142), (70, true, 176), (71, true, 176), (72, true, 176), (73, true, 44), (74, true, 44), (76, true, 88), (78, true, 10), (79, true, 44), (80, false, 856), (81, false, 64), (82, false, 416), (83, false, 240), (84, false, 44), (85, false, 260)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse10)
    (cert := [(0, true, 32), (1, true, 24), (3, true, 4), (4, true, 4), (5, true, 16), (8, true, 16), (9, true, 24), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 12), (14, true, 8), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 8), (20, true, 148), (21, true, 46), (23, true, 16), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 20), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 16), (34, true, 94), (36, true, 16), (37, true, 8), (38, true, 8), (39, true, 4), (40, true, 4), (41, true, 8), (42, true, 16), (43, true, 8), (44, true, 8), (45, true, 16), (46, true, 16), (48, true, 16), (49, true, 6), (50, true, 8), (52, true, 4), (53, true, 8), (54, true, 10), (55, true, 10), (56, true, 16), (57, true, 16), (58, true, 18), (59, true, 18), (61, true, 4), (62, true, 1), (63, true, 2), (65, true, 16), (66, true, 32), (67, true, 32), (68, true, 32), (69, true, 26), (70, true, 16), (71, true, 16), (72, true, 32), (73, true, 8), (74, true, 8), (75, true, 16), (77, true, 2), (79, true, 8), (80, false, 148), (81, false, 20), (82, false, 94), (83, false, 46), (84, false, 8), (85, true, 8)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
