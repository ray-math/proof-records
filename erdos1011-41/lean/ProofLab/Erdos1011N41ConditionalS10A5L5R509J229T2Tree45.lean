import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree2
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree3
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree44
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node360 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    (hpath7 : 1 ≤ x 525)
    : False := by
  by_cases hsplit : x 526 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 526 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node359 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node361 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    (hpath6 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 525 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 525 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node360 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node362 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    (hpath5 : 1 ≤ x 646)
    : False := by
  by_cases hsplit : x 524 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 524 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node361 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node363 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    (hpath4 : 1 ≤ x 521)
    : False := by
  by_cases hsplit : x 646 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 646 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node362 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node364 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    (hpath3 : 1 ≤ x 520)
    : False := by
  by_cases hsplit : x 521 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 521 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node363 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node365 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    (hpath2 : 1 ≤ x 518)
    : False := by
  by_cases hsplit : x 520 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 520 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node364 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node366 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    (hpath1 : 1 ≤ x 517)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node18 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node365 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node367 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 516)
    : False := by
  by_cases hsplit : x 517 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node17 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 517 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node366 x hrows hbounds hidx hpath0 hr

end ProofLab.Erdos1011N41
