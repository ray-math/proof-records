import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse51
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse51)
    (cert := [(0, true, 425), (2, true, 260), (7, true, 425), (10, true, 260), (11, true, 260), (12, true, 260), (13, true, 260), (14, true, 65), (15, true, 260), (16, true, 260), (18, true, 260), (19, true, 260), (20, true, 260), (21, true, 100), (22, true, 100), (23, true, 100), (24, true, 60), (25, true, 40), (26, true, 100), (27, true, 100), (28, true, 100), (29, true, 20), (30, true, 80), (31, true, 60), (32, true, 40), (33, true, 260), (34, true, 100), (35, true, 100), (36, true, 20), (37, true, 80), (38, true, 100), (39, true, 325), (41, true, 260), (42, true, 292), (44, true, 228), (45, true, 260), (46, true, 260), (48, true, 32), (49, true, 324), (50, true, 164), (51, true, 192), (52, true, 292), (53, true, 292), (54, true, 128), (55, true, 3540), (58, true, 260), (59, true, 100), (63, true, 520), (65, true, 520), (66, true, 100), (67, true, 100), (68, true, 100), (69, true, 65), (70, true, 195), (71, true, 100), (72, true, 100), (73, true, 100), (74, true, 100), (75, true, 100), (76, true, 100), (77, true, 100), (78, true, 100), (79, true, 260), (80, true, 100), (81, true, 100), (82, true, 100), (83, true, 100), (84, true, 100), (85, true, 100), (86, true, 100), (87, true, 100), (88, true, 260), (89, true, 260), (90, true, 260), (91, true, 65), (92, true, 130), (93, true, 65), (94, true, 100), (95, true, 100), (96, true, 100), (97, true, 100), (98, true, 100), (99, true, 130), (101, true, 425), (102, true, 165), (103, true, 425), (104, true, 425), (105, true, 425), (106, true, 425), (107, true, 425), (108, true, 425), (109, true, 100), (113, true, 325), (114, false, 3800)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse51_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse51)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (39, true, 2), (40, true, 22), (43, true, 4), (45, true, 2), (47, true, 2), (49, true, 4), (53, true, 4), (56, true, 2), (57, true, 2), (60, true, 3), (61, true, 3), (62, true, 1), (63, true, 3), (64, true, 4), (100, true, 1), (102, true, 2), (103, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (113, true, 2), (115, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse51_subset r hr

end ProofLab.Erdos1011N41
