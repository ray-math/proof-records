import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange366Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange366Table : List Erdos1011PriceWitness := [
  ⟨366, 2, 6, 4, 36⟩,
  ⟨366, 4, 6, 6, 36⟩,
  ⟨366, 8, 6, 4, 36⟩,
  ⟨366, 10, 4, 6, 60⟩,
  ⟨366, 32, 6, 6, 36⟩,
  ⟨366, 34, 4, 6, 60⟩,
  ⟨366, 36, 4, 6, 60⟩,
  ⟨366, 40, 4, 6, 60⟩,
  ⟨366, 42, 4, 6, 72⟩,
  ⟨366, 64, 6, 6, 36⟩,
  ⟨366, 66, 4, 6, 60⟩,
  ⟨366, 68, 4, 6, 60⟩,
  ⟨366, 72, 4, 6, 60⟩,
  ⟨366, 74, 4, 6, 72⟩,
  ⟨366, 96, 4, 6, 60⟩,
  ⟨366, 98, 4, 8, 72⟩,
  ⟨366, 100, 4, 8, 72⟩,
  ⟨366, 104, 4, 8, 72⟩,
  ⟨366, 106, 4, 8, 78⟩,
  ⟨366, 256, 6, 6, 36⟩,
  ⟨366, 258, 4, 6, 60⟩,
  ⟨366, 260, 4, 6, 60⟩,
  ⟨366, 264, 4, 6, 60⟩,
  ⟨366, 266, 4, 6, 72⟩,
  ⟨366, 288, 4, 6, 60⟩,
  ⟨366, 290, 4, 8, 72⟩,
  ⟨366, 292, 4, 8, 72⟩,
  ⟨366, 296, 4, 8, 72⟩,
  ⟨366, 298, 4, 8, 78⟩,
  ⟨366, 320, 4, 6, 60⟩,
  ⟨366, 322, 4, 8, 72⟩,
  ⟨366, 324, 4, 8, 72⟩,
  ⟨366, 328, 4, 8, 72⟩,
  ⟨366, 330, 4, 8, 78⟩,
  ⟨366, 352, 4, 8, 72⟩,
  ⟨366, 354, 2, 10, 80⟩,
  ⟨366, 356, 2, 10, 78⟩,
  ⟨366, 360, 2, 10, 80⟩,
  ⟨366, 362, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange366Keys : erdos1011PriceS9A6L5EdgeRange366Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange366Domain 366 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange366Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange366Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange366 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 367) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange366Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange366Keys erdos1011PriceS9A6L5EdgeRange366Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange366
