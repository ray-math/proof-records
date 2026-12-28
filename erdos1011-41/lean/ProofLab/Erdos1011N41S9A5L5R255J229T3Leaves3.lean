import ProofLab.Erdos1011N41S9A5L5R255J229T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t3_sparse3)
    (cert := [(0, true, 424), (4, true, 1414), (5, true, 422), (7, true, 422), (8, true, 424), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 992), (17, true, 2), (18, true, 422), (19, true, 1414), (20, true, 372), (22, true, 166), (23, true, 82), (24, true, 126), (25, true, 82), (26, true, 42), (27, true, 248), (29, true, 424), (30, true, 422), (31, true, 2), (33, true, 424), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 322), (42, true, 50), (45, true, 2), (46, true, 250), (47, true, 126), (48, true, 40), (49, true, 84), (50, true, 248), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 372), (57, true, 2), (58, true, 168), (59, true, 82), (60, true, 126), (61, true, 124), (62, true, 248), (66, true, 372), (67, true, 2), (69, true, 250), (70, true, 126), (71, true, 124), (73, true, 248), (74, true, 100), (75, true, 222), (76, true, 50), (78, true, 248), (79, true, 198), (80, true, 174), (81, true, 250), (83, true, 248), (85, true, 37), (86, true, 50), (88, true, 124), (90, true, 424), (91, true, 424), (92, true, 424), (93, true, 1416), (94, true, 424), (95, true, 1416), (96, true, 424), (97, true, 1044), (98, true, 424), (99, true, 422), (100, true, 2), (101, false, 992), (103, true, 1836)])
    (bcert := [(102, false, 298), (108, false, 298), (110, false, 174), (116, false, 298), (118, false, 172), (358, false, 296), (364, false, 298), (366, false, 1018), (372, false, 296), (374, false, 1018)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 3 ++ [⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t3_sparse3)
    (cert := [(0, true, 40), (1, true, 30), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 30), (7, true, 24), (8, true, 24), (15, true, 40), (16, true, 10), (20, true, 38), (21, true, 10), (28, true, 10), (29, true, 40), (30, true, 40), (32, true, 16), (33, true, 40), (34, true, 16), (41, true, 6), (43, true, 2), (44, true, 30), (46, true, 10), (51, true, 10), (55, true, 36), (56, true, 2), (58, true, 10), (63, true, 10), (64, true, 34), (65, true, 4), (68, true, 10), (72, true, 10), (76, true, 38), (77, true, 10), (79, true, 38), (82, true, 10), (84, true, 10), (87, true, 1), (88, true, 10), (89, true, 9), (90, true, 40), (91, true, 40), (92, true, 40), (93, true, 10), (96, true, 40), (97, true, 2), (98, true, 40), (99, true, 40), (102, true, 50)])
    (bcert := [(102, false, 12), (108, false, 12), (116, false, 12), (358, false, 12), (364, false, 12), (366, false, 48), (372, false, 12), (374, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
