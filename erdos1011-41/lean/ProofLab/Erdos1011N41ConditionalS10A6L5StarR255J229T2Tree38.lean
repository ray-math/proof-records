import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves148
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree33
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree35
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree36
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree37
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node304 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : x 616 ≤ 0)
    (hpath13 : 1 ≤ x 600)
    (hpath14 : 1 ≤ x 646)
    (hpath15 : 1 ≤ x 692)
    : False := by
  by_cases hsplit : x 742 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node302 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 742 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node303 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node305 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : x 616 ≤ 0)
    (hpath13 : 1 ≤ x 600)
    (hpath14 : 1 ≤ x 646)
    : False := by
  by_cases hsplit : x 692 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node291 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 692 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node304 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node306 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : x 616 ≤ 0)
    (hpath13 : 1 ≤ x 600)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node284 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node305 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node307 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 600 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node269 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 600 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node306 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node308 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : 1 ≤ x 616)
    (hpath13 : x 869 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf297 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node309 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : 1 ≤ x 616)
    (hpath13 : 1 ≤ x 869)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf296 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node310 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    (hpath12 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node308 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node309 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node311 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : 1 ≤ x 652)
    (hpath2 : x 660 ≤ 0)
    (hpath3 : x 620 ≤ 0)
    (hpath4 : x 676 ≤ 0)
    (hpath5 : x 740 ≤ 0)
    (hpath6 : x 868 ≤ 0)
    (hpath7 : x 870 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 884 ≤ 0)
    (hpath10 : x 678 ≤ 0)
    (hpath11 : x 613 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node307 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node310 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

end ProofLab.Erdos1011N41
