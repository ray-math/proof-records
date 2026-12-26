import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Leaves69
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Leaves70
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Tree14
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Tree15
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Tree16

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    (hpath6 : 1 ≤ x 965)
    : False := by
  by_cases hsplit : x 1029 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node126 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 1029 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node135 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    (hpath5 : 1 ≤ x 837)
    : False := by
  by_cases hsplit : x 965 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node125 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 965 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node136 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : x 708 ≤ 0)
    : False := by
  by_cases hsplit : x 837 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node122 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 837 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node137 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node139 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 708)
    (hpath5 : x 692 ≤ 0)
    : False := by
  apply erdos1011_lp_s10a6l5star_R127J101t2_leaf70 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l5star_R127J101t2_node140 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 708)
    (hpath5 : 1 ≤ x 692)
    : False := by
  apply erdos1011_lp_s10a6l5star_R127J101t2_leaf69 x ?_ hbounds ?_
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
theorem erdos1011_lp_s10a6l5star_R127J101t2_node141 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 708)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node139 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node140 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node142 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    (hpath3 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 708 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node138 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 708 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node141 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_node143 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : 1 ≤ x 680)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_s10a6l5star_R127J101t2_node119 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_s10a6l5star_R127J101t2_node142 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

