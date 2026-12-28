import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse45
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse45)
    (cert := [(0, true, 25), (1, true, 22), (2, true, 36), (3, true, 25), (4, true, 36), (5, true, 11), (6, true, 8), (7, true, 6), (8, true, 11), (9, true, 11), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 6), (14, true, 8), (15, true, 10), (16, true, 4), (17, true, 14), (18, true, 2), (19, true, 12), (20, true, 14), (21, true, 12), (22, true, 2), (23, true, 22), (27, true, 4), (28, true, 10), (29, true, 36), (30, true, 22), (31, true, 22), (32, true, 36), (33, true, 36), (34, true, 258), (35, true, 11), (36, true, 114), (37, true, 14), (38, true, 16), (39, true, 17), (40, true, 14), (41, true, 14), (42, true, 11), (43, true, 14), (44, true, 8), (45, true, 25), (46, true, 14), (47, true, 8), (48, true, 11), (49, true, 1), (50, true, 11), (51, true, 11), (52, true, 11), (53, true, 21), (54, true, 1), (55, true, 12), (56, true, 2), (57, true, 14), (58, true, 14), (59, true, 8), (60, true, 6), (61, true, 36), (62, true, 14), (63, true, 14), (64, true, 14), (65, true, 14), (66, true, 14), (67, true, 14), (68, true, 14), (69, true, 36), (70, true, 14), (71, true, 14), (72, true, 14), (73, true, 6), (74, true, 8), (75, true, 36), (76, true, 36), (77, true, 36), (78, true, 22), (79, true, 14), (80, true, 11), (81, true, 22), (82, true, 22), (83, true, 22), (84, true, 36), (85, true, 36), (86, true, 36), (87, true, 36), (88, true, 36), (89, true, 22), (90, true, 14), (93, true, 36), (94, false, 258), (95, false, 114), (97, true, 72), (98, true, 1), (101, false, 14), (102, false, 14), (104, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(521, (1 : Int))], some (1 : Int), none⟩, ⟨[(518, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse45)
    (cert := [(24, true, 1), (25, true, 1), (26, true, 1), (88, true, 1), (91, false, 1), (103, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse45_subset r hr

end ProofLab.Erdos1011N41
