import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves33
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree70
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree77
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree94
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node760 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    (hpath6 : 1 ≤ x 620)
    (hpath7 : 1 ≤ x 600)
    (hpath8 : x 644 ≤ 0)
    (hpath9 : 1 ≤ x 696)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node758 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node759 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node761 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    (hpath6 : 1 ≤ x 620)
    (hpath7 : 1 ≤ x 600)
    (hpath8 : x 644 ≤ 0)
    : False := by
  by_cases hsplit : x 696 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node755 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 696 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node760 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node762 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    (hpath6 : 1 ≤ x 620)
    (hpath7 : 1 ≤ x 600)
    (hpath8 : 1 ≤ x 644)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf67 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node763 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    (hpath6 : 1 ≤ x 620)
    (hpath7 : 1 ≤ x 600)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node761 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node762 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node764 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    (hpath6 : 1 ≤ x 620)
    : False := by
  by_cases hsplit : x 600 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node754 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 600 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node763 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node765 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 996)
    : False := by
  by_cases hsplit : x 620 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node753 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 620 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node764 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node766 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    : False := by
  by_cases hsplit : x 996 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node622 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 996 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node765 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node767 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : 1 ≤ x 660)
    (hpath3 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node565 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node766 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

end ProofLab.Erdos1011N41
