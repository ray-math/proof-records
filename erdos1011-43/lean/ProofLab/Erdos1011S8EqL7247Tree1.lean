import ProofLab.Erdos1011S8EqL7247Leaves0
import ProofLab.Erdos1011S8EqL7247Tree0

/- Staged tree node proofs. Input literal leaves; check actual Lean. -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_node8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 16 ≤ 0)
    (hpath1 : x 17 ≤ 0)
    : False := by
  by_cases hsplit : x 25 ≤ 0
  · exact erdos1011S8EqL7247_node2 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 25 := by omega
    exact erdos1011S8EqL7247_node7 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_node9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 16 ≤ 0)
    (hpath1 : 1 ≤ x 17)
    : False := by
  apply erdos1011S8EqL7247_leaf1 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7247_node10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 16 ≤ 0)
    : False := by
  by_cases hsplit : x 17 ≤ 0
  · exact erdos1011S8EqL7247_node8 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 17 := by omega
    exact erdos1011S8EqL7247_node9 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_node11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 16)
    : False := by
  apply erdos1011S8EqL7247_leaf0 x ?_ hbounds ?_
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
theorem erdos1011S8EqL7247_node12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011S8EqL7247_node10 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011S8EqL7247_node11 x hrows hbounds hidx hr

