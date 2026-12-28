import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Leaves2
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree38
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree39
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree41
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree42
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Tree43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node352 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    (hpath5 : 1 ≤ x 69)
    (hpath6 : 1 ≤ x 15)
    (hpath7 : 1 ≤ x 16)
    (hpath8 : 1 ≤ x 35)
    (hpath9 : 1 ≤ x 17)
    : False := by
  by_cases hsplit : x 59 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node338 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 59 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node351 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node353 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    (hpath5 : 1 ≤ x 69)
    (hpath6 : 1 ≤ x 15)
    (hpath7 : 1 ≤ x 16)
    (hpath8 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 17 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node337 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 17 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node352 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node354 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    (hpath5 : 1 ≤ x 69)
    (hpath6 : 1 ≤ x 15)
    (hpath7 : 1 ≤ x 16)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node332 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node353 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node355 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    (hpath5 : 1 ≤ x 69)
    (hpath6 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 16 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node319 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 16 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node354 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node356 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    (hpath5 : 1 ≤ x 69)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node314 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node355 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node357 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    (hpath4 : 1 ≤ x 29)
    : False := by
  by_cases hsplit : x 69 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node311 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 69 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node356 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node358 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : x 28 ≤ 0)
    : False := by
  by_cases hsplit : x 29 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node306 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 29 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R255J229t3_node357 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_node359 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 600)
    (hpath1 : 1 ≤ x 613)
    (hpath2 : x 8 ≤ 0)
    (hpath3 : 1 ≤ x 28)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf4 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
    · exact hrows r hbase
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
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


end ProofLab.Erdos1011N41
