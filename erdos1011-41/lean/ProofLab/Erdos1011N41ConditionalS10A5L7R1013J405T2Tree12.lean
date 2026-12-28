import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Leaves15
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Leaves16
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree11
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree9
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node96 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    (hpath4 : x 616 ≤ 0)
    (hpath5 : 1 ≤ x 440)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf32 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node97 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    (hpath4 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 440 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node95 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 440 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node96 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node98 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : x 440 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf31 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node99 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 440)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf30 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node100 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    (hpath4 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 440 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node98 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 440 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node99 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node101 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 868)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node97 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node100 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node102 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 868 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node90 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 868 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node101 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node103 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node75 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node102 x hrows hbounds hidx hpath0 hpath1 hr

end ProofLab.Erdos1011N41
