import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Leaves20
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Leaves21
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Tree19
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node160 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 742)
    (hpath10 : x 884 ≤ 0)
    (hpath11 : 1 ≤ x 748)
    : False := by
  apply erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf43 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node161 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 742)
    (hpath10 : x 884 ≤ 0)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node159 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node160 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node162 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 742)
    (hpath10 : 1 ≤ x 884)
    : False := by
  apply erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf42 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node163 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    (hpath8 : 1 ≤ x 684)
    (hpath9 : 1 ≤ x 742)
    : False := by
  by_cases hsplit : x 884 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node161 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 884 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node162 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node164 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    (hpath8 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 742 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node158 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 742 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node163 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node165 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : x 872 ≤ 0)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node157 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node164 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node166 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    (hpath7 : 1 ≤ x 872)
    : False := by
  apply erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_leaf41 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node167 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E10Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E10Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 630)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : x 652 ≤ 0)
    (hpath3 : x 616 ≤ 0)
    (hpath4 : x 617 ≤ 0)
    (hpath5 : x 869 ≤ 0)
    (hpath6 : x 660 ≤ 0)
    : False := by
  by_cases hsplit : x 872 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node165 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 872 := by omega
    exact erdos1011_lp_n41_cond_s10a7l5edge_R255J229t2_node166 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

end ProofLab.Erdos1011N41
