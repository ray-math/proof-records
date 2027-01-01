import ProofLab.Abelian.Spectrum
import ProofLab.Abelian.Bridge

namespace ProofLab.Abelian

theorem iterate_of_rows (u : Uniform85) (r : ℕ) (hr : 1 ≤ r) :
    ∃ v : Word, v.length = 2 * 85^r ∧ Short v 14 := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨w,hw,ha⟩ : ∃ w : Word, w.length = 2 * 85^r ∧ Avoids w := by
      by_cases e : r = 0
      · simpa [e] using avoids_of_rows u 2
      obtain ⟨w,hw,ha⟩ := ih (by omega)
      exact ⟨w,hw,ha.1⟩
    have hp : 0 < 85^r := Nat.pow_pos (by decide)
    obtain ⟨v,hv,hs⟩ := uniform_of_rows u w ha (by omega)
    exact ⟨v,by rw [hv, hw, Nat.pow_succ, ← Nat.mul_assoc 2, Nat.mul_comm 85],hs⟩

theorem Check.iteration (u : Uniform85) : Reference017.Iteration := by
  simpa only [Reference017.Iteration, Check.bounded_iff] using iterate_of_rows u

end ProofLab.Abelian
