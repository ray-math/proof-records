import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange248Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange248Table : List Erdos1011PriceWitness := [
  ⟨248, 8, 8, 8, 46⟩,
  ⟨248, 16, 8, 8, 46⟩,
  ⟨248, 32, 8, 8, 46⟩,
  ⟨248, 40, 8, 10, 72⟩,
  ⟨248, 48, 8, 10, 72⟩,
  ⟨248, 64, 8, 8, 46⟩,
  ⟨248, 72, 8, 10, 72⟩,
  ⟨248, 80, 8, 10, 72⟩,
  ⟨248, 96, 8, 10, 72⟩,
  ⟨248, 104, 8, 10, 86⟩,
  ⟨248, 112, 8, 10, 86⟩,
  ⟨248, 128, 8, 8, 46⟩,
  ⟨248, 136, 8, 10, 72⟩,
  ⟨248, 144, 8, 10, 72⟩,
  ⟨248, 160, 8, 10, 72⟩,
  ⟨248, 168, 8, 10, 86⟩,
  ⟨248, 176, 8, 10, 86⟩,
  ⟨248, 192, 8, 10, 72⟩,
  ⟨248, 200, 8, 10, 86⟩,
  ⟨248, 208, 8, 10, 86⟩,
  ⟨248, 224, 6, 12, 82⟩,
  ⟨248, 232, 6, 12, 82⟩,
  ⟨248, 240, 6, 12, 82⟩,
  ⟨249, 1, 8, 6, 48⟩,
  ⟨249, 8, 8, 6, 48⟩,
  ⟨249, 9, 6, 8, 80⟩,
  ⟨249, 16, 8, 8, 48⟩,
  ⟨249, 32, 8, 8, 48⟩,
  ⟨249, 33, 6, 8, 80⟩,
  ⟨249, 40, 6, 8, 80⟩,
  ⟨249, 41, 6, 8, 96⟩,
  ⟨249, 48, 6, 8, 80⟩,
  ⟨249, 64, 8, 8, 48⟩,
  ⟨249, 65, 6, 8, 80⟩,
  ⟨249, 72, 6, 8, 80⟩,
  ⟨249, 73, 6, 8, 96⟩,
  ⟨249, 80, 6, 8, 80⟩,
  ⟨249, 96, 6, 8, 80⟩,
  ⟨249, 97, 6, 10, 96⟩,
  ⟨249, 104, 6, 10, 96⟩,
  ⟨249, 105, 6, 10, 102⟩,
  ⟨249, 112, 6, 10, 96⟩,
  ⟨249, 128, 8, 8, 48⟩,
  ⟨249, 129, 6, 8, 80⟩,
  ⟨249, 136, 6, 8, 80⟩,
  ⟨249, 137, 6, 8, 96⟩,
  ⟨249, 144, 6, 8, 80⟩,
  ⟨249, 160, 6, 8, 80⟩,
  ⟨249, 161, 6, 10, 96⟩,
  ⟨249, 168, 6, 10, 96⟩,
  ⟨249, 169, 6, 10, 102⟩,
  ⟨249, 176, 6, 10, 96⟩,
  ⟨249, 192, 6, 8, 80⟩,
  ⟨249, 193, 6, 10, 96⟩,
  ⟨249, 200, 6, 10, 96⟩,
  ⟨249, 201, 6, 10, 102⟩,
  ⟨249, 208, 6, 10, 96⟩,
  ⟨249, 224, 6, 10, 96⟩,
  ⟨249, 225, 6, 12, 104⟩,
  ⟨249, 232, 6, 12, 104⟩,
  ⟨249, 233, 6, 12, 100⟩,
  ⟨249, 240, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange248Keys : erdos1011PriceS10A7L5EdgeRange248Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange248Domain 248 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange248Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange248Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange248 {R J : Nat}
    (hR : 248 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange248Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange248Keys erdos1011PriceS10A7L5EdgeRange248Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange248
