import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange366Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange366Table : List Erdos1011PriceWitness := [
  ⟨366, 2, 8, 6, 48⟩,
  ⟨366, 4, 8, 8, 48⟩,
  ⟨366, 8, 8, 6, 48⟩,
  ⟨366, 10, 6, 8, 80⟩,
  ⟨366, 32, 8, 8, 48⟩,
  ⟨366, 34, 6, 8, 80⟩,
  ⟨366, 36, 6, 8, 80⟩,
  ⟨366, 40, 6, 8, 80⟩,
  ⟨366, 42, 6, 8, 96⟩,
  ⟨366, 64, 8, 8, 48⟩,
  ⟨366, 66, 6, 8, 80⟩,
  ⟨366, 68, 6, 8, 80⟩,
  ⟨366, 72, 6, 8, 80⟩,
  ⟨366, 74, 6, 8, 96⟩,
  ⟨366, 96, 6, 8, 80⟩,
  ⟨366, 98, 6, 10, 96⟩,
  ⟨366, 100, 6, 10, 96⟩,
  ⟨366, 104, 6, 10, 96⟩,
  ⟨366, 106, 6, 10, 102⟩,
  ⟨366, 256, 8, 8, 48⟩,
  ⟨366, 258, 6, 8, 80⟩,
  ⟨366, 260, 6, 8, 80⟩,
  ⟨366, 264, 6, 8, 80⟩,
  ⟨366, 266, 6, 8, 96⟩,
  ⟨366, 288, 6, 8, 80⟩,
  ⟨366, 290, 6, 10, 96⟩,
  ⟨366, 292, 6, 10, 96⟩,
  ⟨366, 296, 6, 10, 96⟩,
  ⟨366, 298, 6, 10, 102⟩,
  ⟨366, 320, 6, 8, 80⟩,
  ⟨366, 322, 6, 10, 96⟩,
  ⟨366, 324, 6, 10, 96⟩,
  ⟨366, 328, 6, 10, 96⟩,
  ⟨366, 330, 6, 10, 102⟩,
  ⟨366, 352, 6, 10, 96⟩,
  ⟨366, 354, 6, 12, 104⟩,
  ⟨366, 356, 4, 12, 104⟩,
  ⟨366, 360, 6, 12, 104⟩,
  ⟨366, 362, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange366Keys : erdos1011PriceS10A7L5EdgeRange366Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange366Domain 366 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange366Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange366Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange366 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 367) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange366Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange366Keys erdos1011PriceS10A7L5EdgeRange366Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange366
