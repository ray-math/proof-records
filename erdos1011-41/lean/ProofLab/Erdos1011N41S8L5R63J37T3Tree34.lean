import ProofLab.Erdos1011N41S8L5R63J37T3Leaves0
import ProofLab.Erdos1011N41S8L5R63J37T3Tree33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node272 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    (hpath8 : 1 ≤ x 296)
    (hpath9 : 1 ≤ x 206)
    (hpath10 : 1 ≤ x 212)
    (hpath11 : 1 ≤ x 214)
    (hpath12 : 1 ≤ x 232)
    : False := by
  apply erdos1011_lp_n41_s8l5_R63J37t3_leaf1 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node273 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    (hpath8 : 1 ≤ x 296)
    (hpath9 : 1 ≤ x 206)
    (hpath10 : 1 ≤ x 212)
    (hpath11 : 1 ≤ x 214)
    : False := by
  by_cases hsplit : x 232 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node271 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 232 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node272 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node274 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    (hpath8 : 1 ≤ x 296)
    (hpath9 : 1 ≤ x 206)
    (hpath10 : 1 ≤ x 212)
    : False := by
  by_cases hsplit : x 214 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node270 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 214 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node273 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node275 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    (hpath8 : 1 ≤ x 296)
    (hpath9 : 1 ≤ x 206)
    : False := by
  by_cases hsplit : x 212 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node269 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 212 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node274 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node276 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    (hpath8 : 1 ≤ x 296)
    : False := by
  by_cases hsplit : x 206 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node268 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 206 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node275 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node277 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    (hpath7 : 1 ≤ x 204)
    : False := by
  by_cases hsplit : x 296 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node267 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 296 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node276 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node278 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    (hpath6 : 1 ≤ x 201)
    : False := by
  by_cases hsplit : x 204 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node266 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 204 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node277 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_node279 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 292 ≤ 0)
    (hpath1 : 1 ≤ x 293)
    (hpath2 : 1 ≤ x 229)
    (hpath3 : 1 ≤ x 246)
    (hpath4 : 1 ≤ x 200)
    (hpath5 : 1 ≤ x 244)
    : False := by
  by_cases hsplit : x 201 ≤ 0
  · exact erdos1011_lp_n41_s8l5_R63J37t3_node265 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 201 := by omega
    exact erdos1011_lp_n41_s8l5_R63J37t3_node278 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr


end ProofLab.Erdos1011N41
