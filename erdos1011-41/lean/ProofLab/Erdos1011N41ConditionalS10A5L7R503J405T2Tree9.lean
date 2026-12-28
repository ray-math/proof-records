import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree5
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree7
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree8
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 552)
    (hpath15 : 1 ≤ x 564)
    (hpath16 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 568 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node64 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 568 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 552)
    (hpath15 : 1 ≤ x 564)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node63 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 550)
    (hpath14 : 1 ≤ x 552)
    : False := by
  by_cases hsplit : x 564 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node62 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 564 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node75 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    (hpath12 : 1 ≤ x 548)
    (hpath13 : 1 ≤ x 550)
    : False := by
  by_cases hsplit : x 552 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node61 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 552 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node74 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    (hpath12 : 1 ≤ x 548)
    : False := by
  by_cases hsplit : x 550 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node60 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 550 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node75 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node77 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    (hpath11 : 1 ≤ x 520)
    : False := by
  by_cases hsplit : x 548 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node59 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 548 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node76 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node78 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    (hpath10 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 520 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node58 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 520 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node77 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node79 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : 1 ≤ x 616)
    (hpath3 : 1 ≤ x 628)
    (hpath4 : 1 ≤ x 740)
    (hpath5 : x 678 ≤ 0)
    (hpath6 : x 684 ≤ 0)
    (hpath7 : 1 ≤ x 518)
    (hpath8 : 1 ≤ x 868)
    (hpath9 : 1 ≤ x 502)
    : False := by
  by_cases hsplit : x 517 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node43 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 517 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node78 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

end ProofLab.Erdos1011N41
