import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Leaves32
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree19
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree20
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node168 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    (hpath14 : 1 ≤ x 566)
    (hpath15 : 1 ≤ x 556)
    (hpath16 : 1 ≤ x 558)
    (hpath17 : x 646 ≤ 0)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node162 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node167 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node169 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    (hpath14 : 1 ≤ x 566)
    (hpath15 : 1 ≤ x 556)
    (hpath16 : 1 ≤ x 558)
    (hpath17 : 1 ≤ x 646)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf65 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node170 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    (hpath14 : 1 ≤ x 566)
    (hpath15 : 1 ≤ x 556)
    (hpath16 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node168 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node169 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node171 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    (hpath14 : 1 ≤ x 566)
    (hpath15 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node161 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node170 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node172 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    (hpath14 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node160 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node171 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node173 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    (hpath13 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node159 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node172 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node174 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    (hpath12 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node158 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node173 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node175 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : 1 ≤ x 552)
    (hpath7 : 1 ≤ x 502)
    (hpath8 : 1 ≤ x 517)
    (hpath9 : 1 ≤ x 518)
    (hpath10 : 1 ≤ x 524)
    (hpath11 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node157 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node174 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

end ProofLab.Erdos1011N41
