import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Leaves0
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Tree28
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Tree34

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node280 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    (hpath1 : 1 ≤ x 996)
    : False := by
  apply erdos1011_lp_s10a6l5star_R127J101t2_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l5star_R127J101t2_node281 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 996 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node279 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 996 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node280 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node282 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node228 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node281 x hrows hbounds hidx hr

