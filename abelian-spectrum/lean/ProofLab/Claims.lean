import ProofLab.Abelian.Final

namespace ProofLab.Claims

theorem abelian_unbounded : Abelian.Reference017.Conjecture :=
  Abelian.Check.conjecture (Abelian.unbounded_of_rows Abelian.uniform)
theorem abelian_expansion : Abelian.Reference017.Expansion :=
  Abelian.Check.expansion (fun w hw ha => ⟨_, Abelian.explicit_uniform w hw ha⟩)
theorem abelian_iteration : Abelian.Reference017.Iteration :=
  Abelian.Check.iteration Abelian.uniform
theorem abelian_lengths : Abelian.Reference017.Lengths :=
  Abelian.Check.lengths Abelian.spectrum_iff
theorem abelian_short_lengths : Abelian.Reference017.ShortLengths :=
  Abelian.Check.shortLengths (Abelian.short30_of_rows Abelian.uniform Abelian.variableLength)
theorem abelian_growth : Abelian.Reference017.Growth :=
  Abelian.Check.growth Abelian.growth
theorem abelian_short_growth : Abelian.Reference017.ShortGrowth :=
  Abelian.Check.shortGrowth Abelian.shortGrowth

end ProofLab.Claims
