import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Leaves0
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree13
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree26
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree28
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree32
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree34
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Tree8
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node280 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : 1 ≤ x 236)
    (hpath3 : 1 ≤ x 230)
    (hpath4 : 1 ≤ x 388)
    (hpath5 : 1 ≤ x 372)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node281 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : 1 ≤ x 236)
    (hpath3 : 1 ≤ x 230)
    (hpath4 : 1 ≤ x 388)
    : False := by
  by_cases hsplit : x 372 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node279 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 372 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node280 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node282 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : 1 ≤ x 236)
    (hpath3 : 1 ≤ x 230)
    : False := by
  by_cases hsplit : x 388 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node256 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 388 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node281 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node283 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    (hpath2 : 1 ≤ x 236)
    : False := by
  by_cases hsplit : x 230 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node231 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 230 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node282 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node284 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 360)
    : False := by
  by_cases hsplit : x 236 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node210 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 236 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node283 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node285 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node105 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node284 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node286 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node64 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_cond_s9a5l5_R511J229t1_node285 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
