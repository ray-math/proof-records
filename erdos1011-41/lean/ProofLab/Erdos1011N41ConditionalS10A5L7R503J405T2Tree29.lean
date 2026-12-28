import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree27
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Tree28
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node232 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    (hpath18 : 1 ≤ x 526)
    (hpath19 : 1 ≤ x 556)
    (hpath20 : 1 ≤ x 558)
    (hpath21 : 1 ≤ x 566)
    (hpath22 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 868 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node228 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hsplit
  · have hr : 1 ≤ x 868 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node231 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node233 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    (hpath18 : 1 ≤ x 526)
    (hpath19 : 1 ≤ x 556)
    (hpath20 : 1 ≤ x 558)
    (hpath21 : 1 ≤ x 566)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node227 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node232 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node234 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    (hpath18 : 1 ≤ x 526)
    (hpath19 : 1 ≤ x 556)
    (hpath20 : 1 ≤ x 558)
    : False := by
  by_cases hsplit : x 566 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node224 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 566 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node233 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node235 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    (hpath18 : 1 ≤ x 526)
    (hpath19 : 1 ≤ x 556)
    : False := by
  by_cases hsplit : x 558 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node223 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 558 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node234 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node236 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    (hpath18 : 1 ≤ x 526)
    : False := by
  by_cases hsplit : x 556 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node222 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 556 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node235 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node237 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    (hpath17 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node221 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node236 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node238 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    (hpath16 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node220 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node237 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node239 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 520)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : 1 ≤ x 552)
    (hpath4 : 1 ≤ x 564)
    (hpath5 : 1 ≤ x 568)
    (hpath6 : 1 ≤ x 648)
    (hpath7 : x 676 ≤ 0)
    (hpath8 : x 678 ≤ 0)
    (hpath9 : x 684 ≤ 0)
    (hpath10 : x 628 ≤ 0)
    (hpath11 : x 644 ≤ 0)
    (hpath12 : 1 ≤ x 502)
    (hpath13 : 1 ≤ x 518)
    (hpath14 : 1 ≤ x 550)
    (hpath15 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node219 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node238 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

end ProofLab.Erdos1011N41
