import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree15
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree16
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node136 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 524)
    (hpath15 : 1 ≤ x 526)
    (hpath16 : 1 ≤ x 556)
    (hpath17 : 1 ≤ x 558)
    (hpath18 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 868 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node134 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 868 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node135 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node137 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 524)
    (hpath15 : 1 ≤ x 526)
    (hpath16 : 1 ≤ x 556)
    (hpath17 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node133 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node136 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node138 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 524)
    (hpath15 : 1 ≤ x 526)
    (hpath16 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node132 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node137 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node139 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 524)
    (hpath15 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node131 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node138 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node140 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node130 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node139 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node141 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    (hpath13 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node129 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node140 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node142 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    (hpath12 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node128 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node141 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node143 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : x 548 ≤ 0)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 616)
    (hpath5 : 1 ≤ x 628)
    (hpath6 : x 552 ≤ 0)
    (hpath7 : x 678 ≤ 0)
    (hpath8 : x 684 ≤ 0)
    (hpath9 : x 646 ≤ 0)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node127 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node142 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

end ProofLab.Erdos1011N41
