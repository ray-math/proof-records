import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Leaves38
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Leaves39
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree4
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Tree6
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node56 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 645)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf78 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node57 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    (hpath12 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 645 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node55 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 645 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node56 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node58 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    (hpath11 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node57 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node59 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : x 646 ≤ 0)
    : False := by
  by_cases hsplit : x 517 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 517 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node58 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node60 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    (hpath10 : 1 ≤ x 646)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf77 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node61 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 644 ≤ 0)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node59 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node60 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node62 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : 1 ≤ x 644)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf76 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node63 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 520)
    (hpath1 : x 548 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    (hpath7 : x 552 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node61 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_node62 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

end ProofLab.Erdos1011N41
