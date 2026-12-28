import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse1
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse1)
    (cert := [(0, true, 140), (1, true, 32), (3, true, 70), (4, true, 80), (5, true, 52), (6, true, 100), (7, true, 80), (8, true, 20), (9, true, 48), (10, true, 48), (13, true, 48), (14, true, 20), (15, true, 20), (16, true, 40), (17, true, 32), (18, true, 48), (19, true, 84), (21, true, 48), (23, true, 72), (25, true, 100), (26, true, 92), (27, true, 140), (31, true, 20), (32, true, 224), (35, true, 60), (37, true, 40), (38, true, 40), (39, true, 60), (41, true, 20), (42, true, 20), (44, true, 80), (45, true, 380), (47, true, 20), (49, true, 60), (51, true, 40), (52, true, 40), (53, true, 60), (55, true, 20), (56, true, 20), (60, true, 20), (61, true, 50), (64, true, 60), (65, true, 24), (66, true, 40), (67, true, 40), (70, true, 60), (73, true, 20), (75, true, 20), (77, true, 24), (79, true, 24), (80, true, 1), (81, true, 120), (82, true, 140), (83, true, 140), (84, true, 140), (85, true, 140), (86, true, 120), (87, true, 120), (88, true, 140), (89, true, 80), (91, true, 40), (93, true, 20), (95, true, 30), (96, false, 224), (97, false, 140), (98, false, 380), (99, true, 80), (100, false, 84), (101, true, 192)])
    (bcert := [(102, false, 24), (108, false, 24), (132, false, 24), (164, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse1)
    (cert := [(0, true, 77), (1, true, 47), (2, true, 14), (3, true, 93), (5, true, 71), (6, true, 45), (7, true, 40), (9, true, 22), (10, true, 22), (11, true, 8), (12, true, 8), (13, true, 22), (17, true, 33), (18, true, 22), (20, true, 40), (21, true, 22), (22, true, 31), (23, true, 2), (24, true, 5), (27, true, 356), (28, true, 106), (29, true, 8), (30, true, 8), (31, true, 24), (32, true, 137), (33, true, 16), (34, true, 24), (36, true, 16), (38, true, 16), (39, true, 24), (40, true, 29), (41, true, 53), (42, true, 53), (43, true, 29), (44, true, 24), (45, true, 146), (46, true, 16), (47, true, 24), (48, true, 16), (49, true, 24), (50, true, 16), (52, true, 16), (53, true, 24), (54, true, 29), (55, true, 53), (56, true, 53), (57, true, 29), (58, true, 16), (59, true, 24), (62, true, 24), (63, true, 16), (64, true, 24), (65, true, 27), (68, true, 16), (69, true, 24), (71, true, 29), (72, true, 53), (74, true, 53), (76, true, 29), (78, true, 11), (79, true, 11), (80, true, 1), (81, true, 77), (82, true, 77), (83, true, 77), (84, true, 93), (85, true, 69), (86, true, 93), (87, true, 93), (88, true, 93), (89, true, 24), (90, true, 29), (92, true, 24), (94, true, 16), (96, false, 137), (97, false, 356), (98, false, 146), (99, true, 24), (100, true, 40), (101, false, 34), (102, false, 106)])
    (bcert := [(102, false, 11), (108, false, 11), (132, false, 11), (164, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
