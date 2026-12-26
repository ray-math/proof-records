import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange910Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange910Table : List Erdos1011PriceWitness := [
  ⟨910, 2, 8, 6, 48⟩,
  ⟨910, 4, 8, 8, 48⟩,
  ⟨910, 8, 8, 6, 48⟩,
  ⟨910, 10, 6, 8, 80⟩,
  ⟨910, 128, 8, 8, 48⟩,
  ⟨910, 130, 6, 8, 80⟩,
  ⟨910, 132, 6, 8, 80⟩,
  ⟨910, 136, 6, 8, 80⟩,
  ⟨910, 138, 6, 8, 96⟩,
  ⟨910, 256, 8, 8, 48⟩,
  ⟨910, 258, 6, 8, 80⟩,
  ⟨910, 260, 6, 8, 80⟩,
  ⟨910, 264, 6, 8, 80⟩,
  ⟨910, 266, 6, 8, 96⟩,
  ⟨910, 384, 6, 8, 80⟩,
  ⟨910, 386, 6, 10, 96⟩,
  ⟨910, 388, 6, 10, 96⟩,
  ⟨910, 392, 6, 10, 96⟩,
  ⟨910, 394, 6, 10, 102⟩,
  ⟨910, 512, 8, 8, 48⟩,
  ⟨910, 514, 6, 8, 80⟩,
  ⟨910, 516, 6, 8, 80⟩,
  ⟨910, 520, 6, 8, 80⟩,
  ⟨910, 522, 6, 8, 96⟩,
  ⟨910, 640, 6, 8, 80⟩,
  ⟨910, 642, 6, 10, 96⟩,
  ⟨910, 644, 6, 10, 96⟩,
  ⟨910, 648, 6, 10, 96⟩,
  ⟨910, 650, 6, 10, 102⟩,
  ⟨910, 768, 6, 8, 80⟩,
  ⟨910, 770, 6, 10, 96⟩,
  ⟨910, 772, 6, 10, 96⟩,
  ⟨910, 776, 6, 10, 96⟩,
  ⟨910, 778, 6, 10, 102⟩,
  ⟨910, 896, 6, 10, 96⟩,
  ⟨910, 898, 6, 12, 104⟩,
  ⟨910, 900, 4, 12, 104⟩,
  ⟨910, 904, 6, 12, 104⟩,
  ⟨910, 906, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange910Keys : erdos1011PriceS10A7L5EdgeRange910Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange910Domain 910 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange910Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange910Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange910 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 911) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange910Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange910Keys erdos1011PriceS10A7L5EdgeRange910Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange910
