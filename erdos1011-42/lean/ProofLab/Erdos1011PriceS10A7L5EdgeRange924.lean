import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange924Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange924Table : List Erdos1011PriceWitness := [
  ⟨924, 4, 8, 6, 48⟩,
  ⟨924, 8, 8, 8, 48⟩,
  ⟨924, 16, 8, 6, 48⟩,
  ⟨924, 20, 6, 8, 80⟩,
  ⟨924, 128, 8, 8, 48⟩,
  ⟨924, 132, 6, 8, 80⟩,
  ⟨924, 136, 6, 8, 80⟩,
  ⟨924, 144, 6, 8, 80⟩,
  ⟨924, 148, 6, 8, 96⟩,
  ⟨924, 256, 8, 8, 48⟩,
  ⟨924, 260, 6, 8, 80⟩,
  ⟨924, 264, 6, 8, 80⟩,
  ⟨924, 272, 6, 8, 80⟩,
  ⟨924, 276, 6, 8, 96⟩,
  ⟨924, 384, 6, 8, 80⟩,
  ⟨924, 388, 6, 10, 96⟩,
  ⟨924, 392, 6, 10, 96⟩,
  ⟨924, 400, 6, 10, 96⟩,
  ⟨924, 404, 6, 10, 102⟩,
  ⟨924, 512, 8, 8, 48⟩,
  ⟨924, 516, 6, 8, 80⟩,
  ⟨924, 520, 6, 8, 80⟩,
  ⟨924, 528, 6, 8, 80⟩,
  ⟨924, 532, 6, 8, 96⟩,
  ⟨924, 640, 6, 8, 80⟩,
  ⟨924, 644, 6, 10, 96⟩,
  ⟨924, 648, 6, 10, 96⟩,
  ⟨924, 656, 6, 10, 96⟩,
  ⟨924, 660, 6, 10, 102⟩,
  ⟨924, 768, 6, 8, 80⟩,
  ⟨924, 772, 6, 10, 96⟩,
  ⟨924, 776, 6, 10, 96⟩,
  ⟨924, 784, 6, 10, 96⟩,
  ⟨924, 788, 6, 10, 102⟩,
  ⟨924, 896, 6, 10, 96⟩,
  ⟨924, 900, 6, 12, 104⟩,
  ⟨924, 904, 4, 12, 104⟩,
  ⟨924, 912, 6, 12, 104⟩,
  ⟨924, 916, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange924Keys : erdos1011PriceS10A7L5EdgeRange924Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange924Domain 924 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange924Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange924Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange924 {R J : Nat}
    (hR : 924 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange924Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange924Keys erdos1011PriceS10A7L5EdgeRange924Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange924
