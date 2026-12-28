import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse30
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse30)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (45, true, 18), (48, true, 4), (50, true, 2), (52, true, 2), (56, true, 4), (62, true, 4), (63, true, 2), (64, true, 2), (65, true, 3), (66, true, 3), (67, true, 1), (68, true, 3), (70, true, 4), (98, true, 2), (111, true, 1), (116, true, 2), (117, true, 2), (119, true, 2), (124, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse30)
    (cert := [(0, true, 245), (1, true, 220), (2, true, 120), (3, true, 20), (9, true, 205), (11, true, 195), (13, true, 220), (16, true, 90), (18, true, 220), (19, true, 220), (20, true, 155), (21, true, 155), (22, true, 25), (24, true, 155), (26, true, 25), (27, true, 25), (28, true, 20), (29, true, 5), (30, true, 25), (31, true, 25), (32, true, 25), (33, true, 25), (34, true, 25), (35, true, 25), (36, true, 40), (37, true, 245), (38, true, 25), (39, true, 25), (40, true, 25), (41, true, 25), (42, true, 220), (43, true, 220), (44, true, 1640), (46, true, 155), (47, true, 163), (48, true, 253), (49, true, 49), (50, true, 155), (51, true, 25), (53, true, 25), (54, true, 25), (55, true, 228), (56, true, 9), (57, true, 228), (58, true, 25), (59, true, 163), (60, true, 90), (61, true, 383), (63, true, 155), (66, true, 90), (67, true, 350), (68, true, 25), (69, true, 245), (71, true, 65), (72, true, 310), (73, true, 25), (74, true, 25), (75, true, 25), (76, true, 25), (77, true, 25), (78, true, 25), (79, true, 25), (80, true, 25), (81, true, 310), (82, true, 25), (83, true, 25), (84, true, 25), (85, true, 25), (86, true, 15), (87, true, 10), (88, true, 25), (89, true, 25), (90, true, 25), (91, true, 310), (92, true, 190), (93, true, 120), (94, true, 310), (95, true, 220), (96, true, 90), (97, true, 620), (99, true, 25), (100, true, 25), (101, true, 25), (102, true, 25), (103, true, 145), (104, true, 35), (105, true, 25), (106, true, 10), (107, true, 170), (108, true, 25), (109, true, 25), (110, true, 130), (112, true, 155), (113, true, 125), (114, true, 225), (115, true, 245), (116, true, 245), (117, true, 245), (118, true, 245), (119, true, 220), (120, true, 25), (122, true, 440), (125, false, 1640)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse30_subset r hr

end ProofLab.Erdos1011N41
