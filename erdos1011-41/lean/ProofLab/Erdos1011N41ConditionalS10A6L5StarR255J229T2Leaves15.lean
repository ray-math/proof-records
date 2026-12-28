import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse15
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse15)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 10), (4, true, 12), (6, true, 12), (7, true, 12), (8, true, 2), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (18, true, 12), (19, true, 12), (20, true, 12), (23, true, 12), (24, true, 12), (27, true, 8), (28, true, 2), (29, true, 110), (31, true, 12), (33, true, 12), (35, true, 12), (36, true, 12), (38, true, 10), (39, true, 24), (41, true, 18), (42, true, 18), (43, true, 18), (44, true, 6), (47, true, 24), (50, true, 24), (52, true, 24), (54, true, 10), (57, true, 4), (59, true, 6), (60, true, 10), (62, true, 2), (63, true, 2), (65, true, 6), (66, true, 10), (68, true, 5), (69, true, 1), (70, true, 2), (71, true, 12), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 12), (76, true, 12), (77, true, 12), (79, false, 12), (82, true, 12), (83, false, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse15)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (5, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 10), (19, true, 10), (21, true, 7), (22, true, 3), (23, true, 10), (25, true, 10), (26, true, 5), (27, true, 5), (30, true, 10), (31, true, 10), (32, true, 3), (34, true, 7), (35, true, 35), (36, true, 5), (37, true, 55), (38, true, 10), (39, true, 7), (40, true, 13), (42, true, 4), (44, true, 16), (45, true, 12), (46, true, 14), (48, true, 18), (49, true, 30), (51, true, 5), (53, true, 15), (55, true, 10), (56, true, 5), (58, true, 5), (61, true, 10), (64, true, 10), (67, true, 10), (68, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, false, 10), (80, true, 25), (82, true, 5), (85, false, 50), (88, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse15_subset r hr

end ProofLab.Erdos1011N41
