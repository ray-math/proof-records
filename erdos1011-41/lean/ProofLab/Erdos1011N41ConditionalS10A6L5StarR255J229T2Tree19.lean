import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves185
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves186
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree14
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree15
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree17
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree18
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node152 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    (hpath11 : 1 ≤ x 600)
    (hpath12 : 1 ≤ x 660)
    (hpath13 : 1 ≤ x 678)
    (hpath14 : x 742 ≤ 0)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node144 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node151 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node153 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    (hpath11 : 1 ≤ x 600)
    (hpath12 : 1 ≤ x 660)
    (hpath13 : 1 ≤ x 678)
    (hpath14 : 1 ≤ x 742)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf373 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node154 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    (hpath11 : 1 ≤ x 600)
    (hpath12 : 1 ≤ x 660)
    (hpath13 : 1 ≤ x 678)
    : False := by
  by_cases hsplit : x 742 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node152 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 742 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node153 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node155 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    (hpath11 : 1 ≤ x 600)
    (hpath12 : 1 ≤ x 660)
    : False := by
  by_cases hsplit : x 678 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node141 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 678 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node154 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node156 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    (hpath11 : 1 ≤ x 600)
    : False := by
  by_cases hsplit : x 660 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node126 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 660 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node155 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node157 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 600 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node119 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 600 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node156 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node158 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : 1 ≤ x 616)
    (hpath11 : x 869 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf372 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node159 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 868 ≤ 0)
    (hpath6 : x 870 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 646 ≤ 0)
    (hpath9 : x 613 ≤ 0)
    (hpath10 : 1 ≤ x 616)
    (hpath11 : 1 ≤ x 869)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf371 x ?_ hbounds ?_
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

end ProofLab.Erdos1011N41
