import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange472Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange472Table : List Erdos1011PriceWitness := [
  ⟨472, 8, 8, 8, 46⟩,
  ⟨472, 16, 8, 8, 46⟩,
  ⟨472, 64, 8, 8, 46⟩,
  ⟨472, 72, 8, 10, 72⟩,
  ⟨472, 80, 8, 10, 72⟩,
  ⟨472, 128, 8, 8, 46⟩,
  ⟨472, 136, 8, 10, 72⟩,
  ⟨472, 144, 8, 10, 72⟩,
  ⟨472, 192, 8, 10, 72⟩,
  ⟨472, 200, 8, 10, 86⟩,
  ⟨472, 208, 8, 10, 86⟩,
  ⟨472, 256, 8, 8, 46⟩,
  ⟨472, 264, 8, 10, 72⟩,
  ⟨472, 272, 8, 10, 72⟩,
  ⟨472, 320, 8, 10, 72⟩,
  ⟨472, 328, 8, 10, 86⟩,
  ⟨472, 336, 8, 10, 86⟩,
  ⟨472, 384, 8, 10, 72⟩,
  ⟨472, 392, 8, 10, 86⟩,
  ⟨472, 400, 8, 10, 86⟩,
  ⟨472, 448, 6, 12, 82⟩,
  ⟨472, 456, 6, 12, 82⟩,
  ⟨472, 464, 6, 12, 82⟩,
  ⟨473, 1, 8, 6, 48⟩,
  ⟨473, 8, 8, 6, 48⟩,
  ⟨473, 9, 6, 8, 80⟩,
  ⟨473, 16, 8, 8, 48⟩,
  ⟨473, 64, 8, 8, 48⟩,
  ⟨473, 65, 6, 8, 80⟩,
  ⟨473, 72, 6, 8, 80⟩,
  ⟨473, 73, 6, 8, 96⟩,
  ⟨473, 80, 6, 8, 80⟩,
  ⟨473, 128, 8, 8, 48⟩,
  ⟨473, 129, 6, 8, 80⟩,
  ⟨473, 136, 6, 8, 80⟩,
  ⟨473, 137, 6, 8, 96⟩,
  ⟨473, 144, 6, 8, 80⟩,
  ⟨473, 192, 6, 8, 80⟩,
  ⟨473, 193, 6, 10, 96⟩,
  ⟨473, 200, 6, 10, 96⟩,
  ⟨473, 201, 6, 10, 102⟩,
  ⟨473, 208, 6, 10, 96⟩,
  ⟨473, 256, 8, 8, 48⟩,
  ⟨473, 257, 6, 8, 80⟩,
  ⟨473, 264, 6, 8, 80⟩,
  ⟨473, 265, 6, 8, 96⟩,
  ⟨473, 272, 6, 8, 80⟩,
  ⟨473, 320, 6, 8, 80⟩,
  ⟨473, 321, 6, 10, 96⟩,
  ⟨473, 328, 6, 10, 96⟩,
  ⟨473, 329, 6, 10, 102⟩,
  ⟨473, 336, 6, 10, 96⟩,
  ⟨473, 384, 6, 8, 80⟩,
  ⟨473, 385, 6, 10, 96⟩,
  ⟨473, 392, 6, 10, 96⟩,
  ⟨473, 393, 6, 10, 102⟩,
  ⟨473, 400, 6, 10, 96⟩,
  ⟨473, 448, 6, 10, 96⟩,
  ⟨473, 449, 6, 12, 104⟩,
  ⟨473, 456, 6, 12, 104⟩,
  ⟨473, 457, 6, 12, 100⟩,
  ⟨473, 464, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange472Keys : erdos1011PriceS10A7L5EdgeRange472Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange472Domain 472 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange472Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange472Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange472 {R J : Nat}
    (hR : 472 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange472Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange472Keys erdos1011PriceS10A7L5EdgeRange472Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange472
