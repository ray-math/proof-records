import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange856Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange856Table : List Erdos1011PriceWitness := [
  ⟨856, 8, 8, 8, 46⟩,
  ⟨856, 16, 8, 8, 46⟩,
  ⟨856, 64, 8, 8, 46⟩,
  ⟨856, 72, 8, 10, 72⟩,
  ⟨856, 80, 8, 10, 72⟩,
  ⟨856, 256, 8, 8, 46⟩,
  ⟨856, 264, 8, 10, 72⟩,
  ⟨856, 272, 8, 10, 72⟩,
  ⟨856, 320, 8, 10, 72⟩,
  ⟨856, 328, 8, 10, 86⟩,
  ⟨856, 336, 8, 10, 86⟩,
  ⟨856, 512, 8, 8, 46⟩,
  ⟨856, 520, 8, 10, 72⟩,
  ⟨856, 528, 8, 10, 72⟩,
  ⟨856, 576, 8, 10, 72⟩,
  ⟨856, 584, 8, 10, 86⟩,
  ⟨856, 592, 8, 10, 86⟩,
  ⟨856, 768, 8, 10, 72⟩,
  ⟨856, 776, 8, 10, 86⟩,
  ⟨856, 784, 8, 10, 86⟩,
  ⟨856, 832, 6, 12, 82⟩,
  ⟨856, 840, 6, 12, 82⟩,
  ⟨856, 848, 6, 12, 82⟩,
  ⟨857, 1, 8, 6, 48⟩,
  ⟨857, 8, 8, 6, 48⟩,
  ⟨857, 9, 6, 8, 80⟩,
  ⟨857, 16, 8, 8, 48⟩,
  ⟨857, 64, 8, 8, 48⟩,
  ⟨857, 65, 6, 8, 80⟩,
  ⟨857, 72, 6, 8, 80⟩,
  ⟨857, 73, 6, 8, 96⟩,
  ⟨857, 80, 6, 8, 80⟩,
  ⟨857, 256, 8, 8, 48⟩,
  ⟨857, 257, 6, 8, 80⟩,
  ⟨857, 264, 6, 8, 80⟩,
  ⟨857, 265, 6, 8, 96⟩,
  ⟨857, 272, 6, 8, 80⟩,
  ⟨857, 320, 6, 8, 80⟩,
  ⟨857, 321, 6, 10, 96⟩,
  ⟨857, 328, 6, 10, 96⟩,
  ⟨857, 329, 6, 10, 102⟩,
  ⟨857, 336, 6, 10, 96⟩,
  ⟨857, 512, 8, 8, 48⟩,
  ⟨857, 513, 6, 8, 80⟩,
  ⟨857, 520, 6, 8, 80⟩,
  ⟨857, 521, 6, 8, 96⟩,
  ⟨857, 528, 6, 8, 80⟩,
  ⟨857, 576, 6, 8, 80⟩,
  ⟨857, 577, 6, 10, 96⟩,
  ⟨857, 584, 6, 10, 96⟩,
  ⟨857, 585, 6, 10, 102⟩,
  ⟨857, 592, 6, 10, 96⟩,
  ⟨857, 768, 6, 8, 80⟩,
  ⟨857, 769, 6, 10, 96⟩,
  ⟨857, 776, 6, 10, 96⟩,
  ⟨857, 777, 6, 10, 102⟩,
  ⟨857, 784, 6, 10, 96⟩,
  ⟨857, 832, 6, 10, 96⟩,
  ⟨857, 833, 6, 12, 104⟩,
  ⟨857, 840, 6, 12, 104⟩,
  ⟨857, 841, 6, 12, 100⟩,
  ⟨857, 848, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange856Keys : erdos1011PriceS10A7L5EdgeRange856Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange856Domain 856 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange856Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange856Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange856 {R J : Nat}
    (hR : 856 ≤ R ∧ R < 858) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange856Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange856Keys erdos1011PriceS10A7L5EdgeRange856Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange856
