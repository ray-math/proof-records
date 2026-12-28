import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Leaves26
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree20
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node168 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    (hpath9 : 1 ≤ x 214)
    (hpath10 : 1 ≤ x 230)
    (hpath11 : x 372 ≤ 0)
    (hpath12 : 1 ≤ x 420)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node166 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node167 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node169 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    (hpath9 : 1 ≤ x 214)
    (hpath10 : 1 ≤ x 230)
    (hpath11 : x 372 ≤ 0)
    : False := by
  by_cases hsplit : x 420 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node165 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 420 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node168 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node170 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    (hpath9 : 1 ≤ x 214)
    (hpath10 : 1 ≤ x 230)
    (hpath11 : 1 ≤ x 372)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf53 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node171 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    (hpath9 : 1 ≤ x 214)
    (hpath10 : 1 ≤ x 230)
    : False := by
  by_cases hsplit : x 372 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node169 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 372 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node170 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node172 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    (hpath9 : 1 ≤ x 214)
    : False := by
  by_cases hsplit : x 230 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node164 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 230 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node171 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node173 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    (hpath8 : 1 ≤ x 206)
    : False := by
  by_cases hsplit : x 214 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node163 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 214 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node172 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node174 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    (hpath7 : 1 ≤ x 216)
    : False := by
  by_cases hsplit : x 206 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node162 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 206 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node173 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node175 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : x 236 ≤ 0)
    (hpath3 : 1 ≤ x 244)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : x 204 ≤ 0)
    (hpath6 : 1 ≤ x 212)
    : False := by
  by_cases hsplit : x 216 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node161 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 216 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node174 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

end ProofLab.Erdos1011N41
