import Checker

/-!
# A336687: main theorem

Every positive integer iterates under `f n = τ (σ₁ n) * σ₁ (τ n)`
into one of the 7 cycles (15 listed elements).

Proof: strong induction. For `n ≤ 40000` the orbit check lands in
`cycleList` after 30 steps. For `40001 ≤ n < 1327566` the finite
checker gives `f n < n`. For `n ≥ 1327566` the analytic bound
(`Bound.lean`) gives `f n < n`.

The two finite evaluations use `native_decide`, so the main theorem
depends on `Lean.ofReduceBool` in addition to the standard axioms.
Kernel `decide` for the same checker was measured at ≈0.17 s/value
near `10^6` (≈60 CPU-hours for the full range); see `Checker.lean`.
-/

namespace A336687

/-- Finite check: `f n < n` for `40001 ≤ n < 1327566`. -/
theorem checkLoop_true : checkLoop 1287565 40001 = true := by
  native_decide

/-- Finite check: 30 iterates from any `1 ≤ n ≤ 40000` land in a cycle. -/
theorem checkOrbits_true : checkOrbits = true := by
  native_decide

/-- **Main theorem (A336687 iteration conjecture).**
    Every positive integer reaches one of the 7 cycles under iteration of `f`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m ∈ cycleList, ∃ k : ℕ, f^[k] n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsmall : n ≤ 40000
    · refine ⟨f^[30] n, ?_, 30, rfl⟩
      rw [← iterate_fC_eq_f 30 n hn]
      exact checkOrbits_sound checkOrbits_true n hn hsmall
    · have hlt : f n < n := by
        by_cases hmid : n < 1327566
        · have h := checkLoop_sound 1287565 40001 checkLoop_true n
            (by omega) (by omega)
          rwa [fC_eq_f hn] at h
        · exact f_lt n (by omega)
      obtain ⟨m, hm, k, hk⟩ := ih (f n) hlt (f_pos hn)
      exact ⟨m, hm, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

#print axioms main
#print axioms f_lt
#print axioms fC_eq_f

end A336687
