import ProofLab.Erdos1011S8EqL7255Leaves0
import ProofLab.Erdos1011S8EqL7255Tree2
import ProofLab.Erdos1011S8EqL7255Tree3
import ProofLab.Erdos1011S8EqL7255Tree4
import ProofLab.Erdos1011S8EqL7255Tree5

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : x 16 ≤ 0)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011S8EqL7255_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011S8EqL7255_node47 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 16)
    : False := by
  apply erdos1011S8EqL7255_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    (hpath1 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqL7255_node48 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqL7255_node49 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 5)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqL7255_node31 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqL7255_node50 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7255_node52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (1 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 255 149 1 29 1, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 5 ≤ 0
  · exact erdos1011S8EqL7255_node18 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 5 := by omega
    exact erdos1011S8EqL7255_node51 x hrows hbounds hidx hr

