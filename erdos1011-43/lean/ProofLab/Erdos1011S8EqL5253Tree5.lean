import ProofLab.Erdos1011S8EqL5253Leaves0
import ProofLab.Erdos1011S8EqL5253Tree2
import ProofLab.Erdos1011S8EqL5253Tree4

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : x 47 ≤ 0)
    : False := by
  by_cases hsplit : x 27 ≤ 0
  · exact erdos1011S8EqL5253_node16 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 27 := by omega
    exact erdos1011S8EqL5253_node39 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    (hpath1 : 1 ≤ x 47)
    : False := by
  apply erdos1011S8EqL5253_leaf1 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 14 ≤ 0)
    : False := by
  by_cases hsplit : x 47 ≤ 0
  · exact erdos1011S8EqL5253_node40 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 47 := by omega
    exact erdos1011S8EqL5253_node41 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 14)
    : False := by
  apply erdos1011S8EqL5253_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL5253_node44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 40 13 253 101 2 31 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011S8EqL5253_node42 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011S8EqL5253_node43 x hrows hbounds hidx hr

