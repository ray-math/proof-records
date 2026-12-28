import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Leaves0
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Leaves1
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree24
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node200 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : 1 ≤ x 517)
    (hpath10 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 614 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node198 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 614 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node199 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node201 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node197 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node200 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node202 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : x 684 ≤ 0)
    : False := by
  by_cases hsplit : x 517 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node196 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 517 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node201 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node203 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : x 686 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf2 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node204 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 686)
    (hpath10 : x 616 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf1 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node205 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 686)
    (hpath10 : 1 ≤ x 616)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node206 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 686)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node204 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node205 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node207 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : 1 ≤ x 548)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 564)
    (hpath4 : 1 ≤ x 568)
    (hpath5 : 1 ≤ x 648)
    (hpath6 : 1 ≤ x 678)
    (hpath7 : 1 ≤ x 680)
    (hpath8 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 686 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node203 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 686 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node206 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

end ProofLab.Erdos1011N41
