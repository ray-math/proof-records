import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange252Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange252Table : List Erdos1011PriceWitness := [
  ⟨252, 4, 8, 6, 48⟩,
  ⟨252, 8, 8, 8, 48⟩,
  ⟨252, 16, 8, 6, 48⟩,
  ⟨252, 20, 6, 8, 80⟩,
  ⟨252, 32, 8, 8, 48⟩,
  ⟨252, 36, 6, 8, 80⟩,
  ⟨252, 40, 6, 8, 80⟩,
  ⟨252, 48, 6, 8, 80⟩,
  ⟨252, 52, 6, 8, 96⟩,
  ⟨252, 64, 8, 8, 48⟩,
  ⟨252, 68, 6, 8, 80⟩,
  ⟨252, 72, 6, 8, 80⟩,
  ⟨252, 80, 6, 8, 80⟩,
  ⟨252, 84, 6, 8, 96⟩,
  ⟨252, 96, 6, 8, 80⟩,
  ⟨252, 100, 6, 10, 96⟩,
  ⟨252, 104, 6, 10, 96⟩,
  ⟨252, 112, 6, 10, 96⟩,
  ⟨252, 116, 6, 10, 102⟩,
  ⟨252, 128, 8, 8, 48⟩,
  ⟨252, 132, 6, 8, 80⟩,
  ⟨252, 136, 6, 8, 80⟩,
  ⟨252, 144, 6, 8, 80⟩,
  ⟨252, 148, 6, 8, 96⟩,
  ⟨252, 160, 6, 8, 80⟩,
  ⟨252, 164, 6, 10, 96⟩,
  ⟨252, 168, 6, 10, 96⟩,
  ⟨252, 176, 6, 10, 96⟩,
  ⟨252, 180, 6, 10, 102⟩,
  ⟨252, 192, 6, 8, 80⟩,
  ⟨252, 196, 6, 10, 96⟩,
  ⟨252, 200, 6, 10, 96⟩,
  ⟨252, 208, 6, 10, 96⟩,
  ⟨252, 212, 6, 10, 102⟩,
  ⟨252, 224, 6, 10, 96⟩,
  ⟨252, 228, 6, 12, 104⟩,
  ⟨252, 232, 4, 12, 104⟩,
  ⟨252, 240, 6, 12, 104⟩,
  ⟨252, 244, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange252Keys : erdos1011PriceS10A7L5EdgeRange252Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange252Domain 252 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange252Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange252Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange252 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange252Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange252Keys erdos1011PriceS10A7L5EdgeRange252Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange252
