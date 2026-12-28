import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse3)
    (cert := [(0, true, 930), (1, true, 454), (2, true, 330), (4, true, 516), (5, true, 310), (7, true, 640), (8, true, 620), (9, true, 1510), (10, true, 1240), (11, true, 970), (12, true, 730), (13, true, 1510), (14, true, 930), (15, true, 1550), (16, true, 970), (17, true, 970), (18, true, 40), (19, true, 40), (20, true, 40), (21, true, 40), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 465), (28, true, 40), (29, true, 40), (30, true, 40), (32, true, 465), (33, true, 40), (35, true, 310), (36, true, 155), (37, true, 40), (38, true, 40), (39, true, 40), (41, true, 116), (42, true, 40), (43, true, 40), (44, true, 40), (45, true, 10), (46, true, 30), (47, true, 580), (49, true, 40), (51, true, 465), (52, true, 814), (53, true, 40), (54, true, 40), (55, true, 310), (58, true, 40), (59, true, 465), (61, true, 40), (62, true, 970), (63, true, 465), (64, true, 40), (65, true, 40), (66, true, 40), (67, true, 116), (68, true, 40), (69, true, 40), (70, true, 40), (71, true, 40), (73, true, 930), (74, true, 930), (76, true, 465), (77, true, 1434), (78, true, 1280), (79, true, 40), (80, true, 930), (81, true, 465), (83, true, 40), (85, true, 116), (86, true, 465), (87, true, 40), (88, true, 40), (89, true, 155), (92, true, 1240), (93, true, 40), (94, true, 465), (95, true, 465), (96, true, 930), (98, true, 40), (100, true, 116), (101, true, 156), (103, true, 116), (104, true, 40), (105, true, 116), (107, true, 1046), (108, true, 40), (109, true, 40), (110, true, 40), (111, true, 40), (112, true, 58), (113, true, 407), (114, true, 970), (115, true, 930), (116, true, 1550), (117, true, 780), (118, true, 930), (119, true, 40), (120, false, 580), (123, true, 814), (124, false, 310), (125, true, 1860), (126, true, 2714), (127, true, 970)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 4 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse3)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 10), (27, true, 1), (31, true, 1), (34, true, 1), (40, true, 2), (48, true, 10), (50, true, 1), (56, true, 2), (57, true, 2), (60, true, 1), (63, true, 1), (67, true, 2), (72, true, 8), (75, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (84, true, 2), (86, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (94, true, 1), (96, true, 1), (97, true, 2), (99, true, 2), (101, true, 2), (102, true, 2), (105, true, 2), (106, true, 4), (112, true, 1), (114, true, 2), (116, true, 2), (118, true, 2), (121, true, 10), (124, true, 4), (126, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
