import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse54
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse54)
    (cert := [(0, true, 11), (1, true, 1), (2, true, 1), (3, true, 7), (4, true, 1), (5, true, 1), (6, true, 11), (9, true, 11), (10, true, 4), (11, true, 4), (15, true, 11), (16, true, 11), (19, true, 12), (25, true, 6), (27, true, 2), (29, true, 1), (30, true, 1), (32, true, 8), (33, true, 4), (34, true, 11), (35, true, 4), (37, true, 6), (38, true, 4), (39, true, 7), (40, true, 7), (41, true, 7), (42, true, 11), (49, true, 2), (58, true, 2), (63, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (71, true, 2), (72, true, 1), (73, true, 10), (74, true, 11), (75, true, 11), (76, true, 11), (77, true, 10), (78, true, 10), (79, true, 5), (80, true, 11), (81, true, 11), (82, true, 11), (85, true, 5), (86, false, 8), (87, true, 11), (89, true, 15), (90, true, 11), (91, false, 12), (92, true, 22)])
    (bcert := [(102, false, 2), (108, false, 2), (116, false, 2), (356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse54_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse54)
    (cert := [(0, true, 526), (3, true, 258), (6, true, 430), (7, true, 382), (8, true, 430), (9, true, 296), (10, true, 172), (11, true, 172), (12, true, 96), (13, true, 96), (14, true, 48), (17, true, 90), (18, true, 6), (20, true, 134), (21, true, 96), (22, true, 4), (23, true, 92), (24, true, 96), (25, true, 406), (26, true, 86), (28, true, 96), (31, true, 86), (32, true, 338), (33, true, 172), (34, true, 430), (35, true, 172), (36, true, 96), (37, true, 258), (38, true, 172), (39, true, 354), (40, true, 354), (41, true, 354), (42, true, 430), (43, true, 96), (44, true, 96), (45, true, 96), (46, true, 96), (47, true, 96), (48, true, 96), (49, true, 86), (50, true, 96), (51, true, 96), (52, true, 88), (53, true, 8), (54, true, 96), (55, true, 96), (56, true, 2), (57, true, 94), (58, true, 86), (59, true, 96), (60, true, 8), (61, true, 88), (62, true, 96), (63, true, 86), (64, true, 96), (65, true, 96), (66, true, 96), (67, true, 86), (68, true, 86), (70, true, 96), (71, true, 86), (72, true, 117), (73, true, 526), (74, true, 526), (75, true, 526), (76, true, 526), (77, true, 526), (78, true, 526), (79, true, 168), (80, true, 526), (81, true, 526), (82, true, 430), (83, true, 96), (84, true, 24), (86, false, 338), (87, true, 430), (89, true, 804), (90, true, 430), (91, true, 134), (92, false, 48)])
    (bcert := [(102, false, 86), (108, false, 86), (116, false, 86), (356, false, 86)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse54_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
