import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange255J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS10A7L5EdgeRange255J0Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 4, 4, 48⟩,
  ⟨255, 2, 4, 4, 48⟩,
  ⟨255, 4, 4, 4, 48⟩,
  ⟨255, 5, 4, 6, 74⟩,
  ⟨255, 8, 4, 4, 48⟩,
  ⟨255, 9, 4, 6, 74⟩,
  ⟨255, 10, 4, 6, 74⟩,
  ⟨255, 16, 4, 4, 48⟩,
  ⟨255, 18, 4, 6, 74⟩,
  ⟨255, 20, 4, 6, 74⟩,
  ⟨255, 32, 4, 4, 48⟩,
  ⟨255, 33, 4, 6, 74⟩,
  ⟨255, 34, 4, 6, 74⟩,
  ⟨255, 36, 4, 6, 74⟩,
  ⟨255, 37, 4, 8, 96⟩,
  ⟨255, 40, 4, 6, 74⟩,
  ⟨255, 41, 4, 8, 96⟩,
  ⟨255, 42, 4, 8, 96⟩,
  ⟨255, 48, 4, 6, 74⟩,
  ⟨255, 50, 4, 8, 96⟩,
  ⟨255, 52, 4, 8, 96⟩,
  ⟨255, 64, 4, 4, 48⟩,
  ⟨255, 65, 4, 6, 74⟩,
  ⟨255, 66, 4, 6, 74⟩,
  ⟨255, 68, 4, 6, 74⟩,
  ⟨255, 69, 4, 8, 96⟩,
  ⟨255, 72, 4, 6, 74⟩,
  ⟨255, 73, 4, 8, 96⟩,
  ⟨255, 74, 4, 8, 96⟩,
  ⟨255, 80, 4, 6, 74⟩,
  ⟨255, 82, 4, 8, 96⟩,
  ⟨255, 84, 4, 8, 96⟩,
  ⟨255, 96, 4, 6, 74⟩,
  ⟨255, 97, 4, 8, 96⟩,
  ⟨255, 98, 4, 8, 96⟩,
  ⟨255, 100, 4, 8, 96⟩,
  ⟨255, 101, 4, 10, 114⟩,
  ⟨255, 104, 4, 8, 96⟩,
  ⟨255, 105, 4, 10, 114⟩,
  ⟨255, 106, 4, 10, 114⟩,
  ⟨255, 112, 4, 8, 96⟩,
  ⟨255, 114, 4, 10, 114⟩,
  ⟨255, 116, 4, 10, 114⟩,
  ⟨255, 128, 4, 4, 48⟩,
  ⟨255, 129, 4, 6, 74⟩,
  ⟨255, 130, 4, 6, 74⟩,
  ⟨255, 132, 4, 6, 74⟩,
  ⟨255, 133, 4, 8, 96⟩,
  ⟨255, 136, 4, 6, 74⟩,
  ⟨255, 137, 4, 8, 96⟩,
  ⟨255, 138, 4, 8, 96⟩,
  ⟨255, 144, 4, 6, 74⟩,
  ⟨255, 146, 4, 8, 96⟩,
  ⟨255, 148, 4, 8, 96⟩,
  ⟨255, 160, 4, 6, 74⟩,
  ⟨255, 161, 4, 8, 96⟩,
  ⟨255, 162, 4, 8, 96⟩,
  ⟨255, 164, 4, 8, 96⟩,
  ⟨255, 165, 4, 10, 114⟩,
  ⟨255, 168, 4, 8, 96⟩,
  ⟨255, 169, 4, 10, 114⟩,
  ⟨255, 170, 4, 10, 114⟩,
  ⟨255, 176, 4, 8, 96⟩,
  ⟨255, 178, 4, 10, 114⟩,
  ⟨255, 180, 4, 10, 114⟩,
  ⟨255, 192, 4, 6, 74⟩,
  ⟨255, 193, 4, 8, 96⟩,
  ⟨255, 194, 4, 8, 96⟩,
  ⟨255, 196, 4, 8, 96⟩,
  ⟨255, 197, 4, 10, 114⟩,
  ⟨255, 200, 4, 8, 96⟩,
  ⟨255, 201, 4, 10, 114⟩,
  ⟨255, 202, 4, 10, 114⟩,
  ⟨255, 208, 4, 8, 96⟩,
  ⟨255, 210, 4, 10, 114⟩,
  ⟨255, 212, 4, 10, 114⟩,
  ⟨255, 224, 4, 8, 96⟩,
  ⟨255, 225, 4, 10, 114⟩,
  ⟨255, 226, 4, 10, 114⟩,
  ⟨255, 228, 4, 10, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange255J0Keys : erdos1011PriceS10A7L5EdgeRange255J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange255J0Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange255J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange255J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange255J0 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange255J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange255J0Keys erdos1011PriceS10A7L5EdgeRange255J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange255J0
