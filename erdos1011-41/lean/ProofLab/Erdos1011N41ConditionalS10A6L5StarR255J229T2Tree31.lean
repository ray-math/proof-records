import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves160
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves161
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Leaves162
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Tree30
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node248 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    (hpath13 : x 870 ≤ 0)
    (hpath14 : 1 ≤ x 17)
    (hpath15 : x 660 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf324 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node249 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    (hpath13 : x 870 ≤ 0)
    (hpath14 : 1 ≤ x 17)
    (hpath15 : 1 ≤ x 660)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf323 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node250 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    (hpath13 : x 870 ≤ 0)
    (hpath14 : 1 ≤ x 17)
    : False := by
  by_cases hsplit : x 660 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node248 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 660 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node249 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node251 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    (hpath13 : x 870 ≤ 0)
    : False := by
  by_cases hsplit : x 17 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node247 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 17 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node250 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node252 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    (hpath13 : 1 ≤ x 870)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf322 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node253 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : x 28 ≤ 0)
    : False := by
  by_cases hsplit : x 870 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node251 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 870 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node252 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node254 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    (hpath12 : 1 ≤ x 28)
    : False := by
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf321 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node255 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 630 ≤ 0)
    (hpath1 : x 652 ≤ 0)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : x 884 ≤ 0)
    (hpath5 : x 876 ≤ 0)
    (hpath6 : 1 ≤ x 613)
    (hpath7 : 1 ≤ x 740)
    (hpath8 : 1 ≤ x 600)
    (hpath9 : 1 ≤ x 616)
    (hpath10 : 1 ≤ x 646)
    (hpath11 : x 8 ≤ 0)
    : False := by
  by_cases hsplit : x 28 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node253 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 28 := by omega
    exact erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_node254 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

end ProofLab.Erdos1011N41
