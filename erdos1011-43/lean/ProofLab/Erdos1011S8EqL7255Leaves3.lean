import ProofLab.Erdos1011S8EqL7255RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l7_255 잎 3개 (파트 3). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 9), (23, true, 3), (36, true, 10), (43, true, 3), (46, true, 3), (52, true, 9), (55, true, 3), (66, true, 6), (82, true, 6), (90, true, 6), (97, true, 9), (101, true, 6), (105, true, 6), (107, true, 4), (108, true, 1), (109, true, 4), (134, true, 4), (139, true, 3), (157, true, 6), (169, true, 7), (182, true, 3), (185, true, 4), (188, true, 2), (192, true, 2), (196, true, 7), (214, true, 3), (218, true, 3), (235, true, 3), (267, true, 3), (473, true, 9), (475, true, 13), (476, true, 10), (477, true, 6), (505, true, 3), (534, true, 4), (1388, true, 10), (1389, true, 6), (1390, true, 9), (1391, false, 26)]
    [(102, false, 3), (108, false, 3), (132, false, 3), (164, false, 3)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 22), (21, true, 18), (36, true, 6), (43, true, 6), (46, true, 22), (52, true, 22), (55, true, 18), (134, true, 6), (136, true, 6), (139, true, 4), (158, true, 6), (167, true, 12), (171, true, 4), (175, true, 12), (182, true, 12), (193, true, 12), (200, true, 4), (212, true, 4), (218, true, 2), (219, true, 2), (288, true, 3), (472, true, 6), (473, true, 4), (475, true, 10), (476, true, 18), (477, true, 6), (492, true, 12), (505, true, 4), (1388, true, 6), (1389, true, 10), (1390, true, 10), (1391, true, 18), (1392, false, 68)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7255Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7255Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 15), (1, true, 12), (36, true, 12), (43, true, 12), (46, true, 15), (51, true, 11), (52, true, 15), (139, true, 3), (158, true, 12), (170, true, 3), (197, true, 3), (212, true, 1), (213, true, 1), (214, true, 1), (218, true, 3), (288, true, 6), (472, true, 12), (473, true, 3), (475, true, 15), (476, true, 12), (477, true, 12), (505, true, 3), (1388, true, 12), (1389, true, 15), (1390, true, 15), (1391, true, 12), (1392, true, 12)]
    [] (by decide +kernel) x
    hrows hbounds hidx

