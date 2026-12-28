import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree22
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree24
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree25
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree28
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree29
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Tree39
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node320 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 716)
    (hpath20 : 1 ≤ x 728)
    (hpath21 : 1 ≤ x 616)
    (hpath22 : 1 ≤ x 644)
    (hpath23 : 1 ≤ x 740)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node238 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node319 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hpath23 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node321 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 716)
    (hpath20 : 1 ≤ x 728)
    (hpath21 : 1 ≤ x 616)
    (hpath22 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node229 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node320 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hpath22 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node322 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 716)
    (hpath20 : 1 ≤ x 728)
    (hpath21 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node206 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node321 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hpath21 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node323 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 716)
    (hpath20 : 1 ≤ x 728)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node195 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node322 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hpath20 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node324 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    (hpath19 : 1 ≤ x 716)
    : False := by
  by_cases hsplit : x 728 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node180 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hsplit
  · have hr : 1 ≤ x 728 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node323 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hpath19 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node325 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    (hpath18 : 1 ≤ x 596)
    : False := by
  by_cases hsplit : x 716 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node179 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 716 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node324 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node326 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    (hpath17 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 596 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node178 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 596 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node325 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node327 (x : Nat → Int)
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
    (hpath7 : 1 ≤ x 613)
    (hpath8 : 1 ≤ x 564)
    (hpath9 : 1 ≤ x 566)
    (hpath10 : 1 ≤ x 568)
    (hpath11 : 1 ≤ x 580)
    (hpath12 : 1 ≤ x 581)
    (hpath13 : 1 ≤ x 582)
    (hpath14 : 1 ≤ x 584)
    (hpath15 : 1 ≤ x 588)
    (hpath16 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node177 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R255J229t2_node326 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

end ProofLab.Erdos1011N41
