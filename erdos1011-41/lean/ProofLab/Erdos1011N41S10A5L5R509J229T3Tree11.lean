import ProofLab.Erdos1011N41S10A5L5R509J229T3Leaves0
import ProofLab.Erdos1011N41S10A5L5R509J229T3Tree10
import ProofLab.Erdos1011N41S10A5L5R509J229T3Tree2
import ProofLab.Erdos1011N41S10A5L5R509J229T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    (hpath18 : x 1166 ≤ 0)
    (hpath19 : 1 ≤ x 568)
    (hpath20 : 1 ≤ x 549)
    (hpath21 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 557 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 557 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node87 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    (hpath18 : x 1166 ≤ 0)
    (hpath19 : 1 ≤ x 568)
    (hpath20 : 1 ≤ x 549)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node88 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    (hpath18 : x 1166 ≤ 0)
    (hpath19 : 1 ≤ x 568)
    : False := by
  by_cases hsplit : x 549 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 549 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node89 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    (hpath18 : x 1166 ≤ 0)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node90 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    (hpath18 : 1 ≤ x 1166)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R509J229t3_leaf1 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    (hpath17 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 1166 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node91 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 1166 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node92 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node94 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    (hpath16 : 1 ≤ x 58)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node93 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_node95 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 613)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 644)
    (hpath3 : 1 ≤ x 676)
    (hpath4 : 1 ≤ x 516)
    (hpath5 : 1 ≤ x 517)
    (hpath6 : 1 ≤ x 740)
    (hpath7 : 1 ≤ x 524)
    (hpath8 : 1 ≤ x 518)
    (hpath9 : 1 ≤ x 520)
    (hpath10 : x 1198 ≤ 0)
    (hpath11 : 1 ≤ x 525)
    (hpath12 : 1 ≤ x 521)
    (hpath13 : 1 ≤ x 532)
    (hpath14 : 1 ≤ x 548)
    (hpath15 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 58 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R509J229t3_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 58 := by omega
    exact erdos1011_lp_n41_s10a5l5_R509J229t3_node94 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr


end ProofLab.Erdos1011N41
