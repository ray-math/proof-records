import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree12
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree13
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree14
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree8
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node120 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    (hpath18 : 1 ≤ x 644)
    (hpath19 : 1 ≤ x 621)
    (hpath20 : 1 ≤ x 676)
    (hpath21 : 1 ≤ x 869)
    (hpath22 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 45 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node116 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hsplit
  · have hr : 1 ≤ x 45 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node119 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node121 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    (hpath18 : 1 ≤ x 644)
    (hpath19 : 1 ≤ x 621)
    (hpath20 : 1 ≤ x 676)
    (hpath21 : 1 ≤ x 869)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node107 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node120 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node122 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    (hpath18 : 1 ≤ x 644)
    (hpath19 : 1 ≤ x 621)
    (hpath20 : 1 ≤ x 676)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node106 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node121 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node123 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    (hpath18 : 1 ≤ x 644)
    (hpath19 : 1 ≤ x 621)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node105 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node122 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node124 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    (hpath18 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 621 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node104 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 621 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node123 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node125 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    (hpath17 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node103 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node124 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node126 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node102 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node125 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node127 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 549)
    (hpath1 : 1 ≤ x 550)
    (hpath2 : 1 ≤ x 552)
    (hpath3 : 1 ≤ x 553)
    (hpath4 : 1 ≤ x 556)
    (hpath5 : 1 ≤ x 557)
    (hpath6 : 1 ≤ x 558)
    (hpath7 : x 613 ≤ 0)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node126 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

end ProofLab.Erdos1011N41
