import ProofLab.Erdos1011N41S9A5L5R63J37T3Leaves12
import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree2
import ProofLab.Erdos1011N41S9A5L5R63J37T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : x 364 ≤ 0)
    (hpath11 : x 372 ≤ 0)
    (hpath12 : 1 ≤ x 374)
    (hpath13 : 1 ≤ x 424)
    : False := by
  by_cases hsplit : x 485 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 485 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : x 364 ≤ 0)
    (hpath11 : x 372 ≤ 0)
    (hpath12 : 1 ≤ x 374)
    : False := by
  by_cases hsplit : x 424 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 424 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : x 364 ≤ 0)
    (hpath11 : x 372 ≤ 0)
    : False := by
  by_cases hsplit : x 374 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 374 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : x 364 ≤ 0)
    (hpath11 : 1 ≤ x 372)
    : False := by
  apply erdos1011_lp_n41_s9a5l5_R63J37t3_leaf25 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : x 364 ≤ 0)
    : False := by
  by_cases hsplit : x 372 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 372 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    (hpath10 : 1 ≤ x 364)
    : False := by
  apply erdos1011_lp_n41_s9a5l5_R63J37t3_leaf24 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    (hpath9 : 1 ≤ x 421)
    : False := by
  by_cases hsplit : x 364 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node36 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 364 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node37 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 342)
    (hpath1 : 1 ≤ x 344)
    (hpath2 : x 357 ≤ 0)
    (hpath3 : x 360 ≤ 0)
    (hpath4 : 1 ≤ x 365)
    (hpath5 : x 388 ≤ 0)
    (hpath6 : 1 ≤ x 390)
    (hpath7 : x 358 ≤ 0)
    (hpath8 : 1 ≤ x 396)
    : False := by
  by_cases hsplit : x 421 ≤ 0
  · exact erdos1011_lp_n41_s9a5l5_R63J37t3_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 421 := by omega
    exact erdos1011_lp_n41_s9a5l5_R63J37t3_node38 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
