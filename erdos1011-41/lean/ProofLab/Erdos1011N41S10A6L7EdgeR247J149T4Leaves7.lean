import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse7)
    (cert := [(0, true, 654), (1, true, 654), (2, true, 574), (3, true, 654), (4, true, 574), (5, true, 574), (6, true, 574), (7, true, 574), (8, true, 654), (9, true, 80), (10, true, 38), (11, true, 42), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 287), (16, true, 80), (17, true, 80), (18, true, 80), (19, true, 287), (20, true, 80), (21, true, 287), (22, true, 164), (23, true, 80), (24, true, 80), (25, true, 80), (26, true, 80), (27, true, 80), (28, true, 80), (29, true, 14), (30, true, 66), (31, true, 80), (32, true, 574), (33, true, 574), (34, true, 574), (35, true, 574), (36, true, 574), (37, true, 287), (38, true, 80), (39, true, 80), (40, true, 80), (41, true, 287), (42, true, 80), (43, true, 654), (44, true, 240), (45, true, 320), (46, true, 287), (47, true, 164), (48, true, 80), (49, true, 80), (50, true, 80), (51, true, 80), (52, true, 80), (53, true, 80), (54, true, 80), (55, true, 56), (56, true, 24), (57, true, 287), (58, true, 80), (59, true, 127), (60, true, 654), (61, true, 164), (62, true, 287), (63, true, 80), (64, true, 80), (65, true, 80), (66, true, 574), (67, true, 287), (68, true, 80), (69, true, 287), (70, true, 654), (71, true, 80), (72, true, 80), (73, true, 47), (74, true, 164), (75, true, 164), (76, true, 164), (77, true, 164), (78, true, 82), (79, true, 574), (80, true, 82), (81, true, 80), (82, true, 80), (83, true, 80), (84, true, 28), (85, true, 52), (86, true, 14), (87, true, 66), (88, true, 80), (89, true, 80), (90, true, 80), (91, true, 82), (92, true, 205), (93, true, 654), (94, true, 654), (95, true, 654), (96, true, 654), (97, true, 574), (98, true, 80), (99, true, 2296), (100, true, 574), (101, true, 1214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
