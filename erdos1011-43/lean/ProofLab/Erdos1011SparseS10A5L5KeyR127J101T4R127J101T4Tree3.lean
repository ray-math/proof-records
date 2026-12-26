import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Leaves7
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Tree0
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Tree1
import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Tree2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    (hpath4 : x 616 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    (hpath4 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : x 644 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a5l5_R127J101t4_leaf29 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
theorem erdos1011_lp_s10a5l5_R127J101t4_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 644)
    : False := by
  apply erdos1011_lp_s10a5l5_R127J101t4_leaf28 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
theorem erdos1011_lp_s10a5l5_R127J101t4_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    (hpath4 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    (hpath3 : 1 ≤ x 772)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 621)
    : False := by
  by_cases hsplit : x 772 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 772 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 596)
    (hpath1 : x 613 ≤ 0)
    : False := by
  by_cases hsplit : x 621 ≤ 0
  · exact erdos1011_lp_s10a5l5_R127J101t4_node7 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 621 := by omega
    exact erdos1011_lp_s10a5l5_R127J101t4_node30 x hrows hbounds hidx hpath0 hpath1 hr

