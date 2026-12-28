import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Sparse32
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse32)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (19, true, 10), (21, true, 5), (22, true, 5), (23, true, 3), (24, true, 6), (25, true, 6), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (48, true, 10), (56, true, 5), (57, true, 10), (58, true, 5), (59, true, 3), (60, true, 6), (61, true, 6), (62, true, 1), (63, true, 11), (66, true, 10), (94, true, 5), (97, true, 10), (106, true, 10), (107, true, 10), (109, true, 10), (110, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse32_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse32)
    (cert := [(0, true, 40), (3, true, 25), (4, true, 15), (6, true, 10), (7, true, 10), (10, true, 40), (11, true, 25), (14, true, 25), (15, true, 25), (16, true, 25), (17, true, 8), (18, true, 25), (20, true, 7), (21, true, 16), (22, true, 16), (24, true, 24), (25, true, 24), (26, true, 16), (27, true, 16), (28, true, 30), (29, true, 9), (30, true, 9), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 15), (38, true, 5), (39, true, 10), (40, true, 95), (41, true, 10), (42, true, 5), (44, true, 32), (47, true, 95), (49, true, 15), (50, true, 15), (51, true, 10), (52, true, 5), (53, true, 10), (54, true, 5), (55, true, 25), (56, true, 16), (58, true, 16), (60, true, 24), (61, true, 24), (63, true, 32), (64, true, 340), (65, true, 15), (66, true, 32), (67, true, 15), (68, true, 15), (69, true, 15), (70, true, 15), (71, true, 15), (72, true, 15), (73, true, 15), (74, true, 15), (75, true, 15), (76, true, 15), (77, true, 15), (78, true, 15), (79, true, 15), (80, true, 10), (81, true, 5), (82, true, 15), (83, true, 15), (84, true, 15), (85, true, 15), (86, true, 15), (87, true, 15), (88, true, 15), (89, true, 5), (90, true, 10), (91, true, 15), (92, true, 10), (93, true, 5), (94, true, 16), (95, true, 40), (96, true, 8), (97, true, 40), (98, true, 40), (99, true, 40), (100, true, 40), (101, true, 135), (102, true, 15), (103, true, 15), (104, true, 95), (105, true, 25), (106, false, 95), (107, false, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R1013J405t2_sparse32_subset r hr

end ProofLab.Erdos1011N41
