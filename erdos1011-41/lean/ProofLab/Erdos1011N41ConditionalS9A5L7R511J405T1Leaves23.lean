import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Sparse23
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse23)
    (cert := [(0, true, 20), (3, true, 12), (6, true, 20), (8, true, 20), (9, true, 12), (11, true, 20), (12, true, 20), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 12), (17, true, 20), (18, true, 24), (20, true, 8), (21, true, 12), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 24), (26, true, 10), (27, true, 4), (28, true, 4), (30, true, 4), (31, true, 1), (32, true, 10), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 10), (43, true, 20), (44, true, 20), (45, true, 12), (48, true, 20), (49, false, 24), (50, false, 24)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse23)
    (cert := [(0, true, 32), (1, true, 4), (2, true, 4), (3, true, 24), (4, true, 4), (5, true, 4), (6, true, 32), (7, true, 4), (9, true, 24), (10, true, 4), (11, true, 32), (12, true, 32), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 12), (17, true, 32), (19, true, 32), (20, true, 20), (21, true, 12), (22, true, 32), (23, true, 32), (24, true, 32), (25, true, 36), (26, true, 18), (27, true, 4), (29, true, 4), (30, true, 4), (31, true, 5), (32, true, 10), (33, true, 32), (34, true, 32), (35, true, 32), (36, true, 28), (37, true, 28), (38, true, 32), (39, true, 32), (40, true, 32), (42, true, 14), (43, true, 32), (44, true, 32), (45, true, 24), (46, true, 12), (48, true, 32), (49, false, 36), (50, true, 32)])
    (bcert := [(102, false, 4), (108, false, 4), (132, false, 4), (164, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l7_R511J405t1_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
