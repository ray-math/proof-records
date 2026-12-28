import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range430Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 8, 6, 48⟩,
  ⟨430, 4, 8, 8, 48⟩,
  ⟨430, 8, 8, 6, 48⟩,
  ⟨430, 10, 6, 8, 80⟩,
  ⟨430, 32, 8, 8, 48⟩,
  ⟨430, 34, 6, 8, 80⟩,
  ⟨430, 36, 6, 8, 80⟩,
  ⟨430, 40, 6, 8, 80⟩,
  ⟨430, 42, 6, 8, 96⟩,
  ⟨430, 128, 8, 8, 48⟩,
  ⟨430, 130, 6, 8, 80⟩,
  ⟨430, 132, 6, 8, 80⟩,
  ⟨430, 136, 6, 8, 80⟩,
  ⟨430, 138, 6, 8, 96⟩,
  ⟨430, 160, 6, 8, 80⟩,
  ⟨430, 162, 6, 10, 94⟩,
  ⟨430, 164, 6, 10, 92⟩,
  ⟨430, 168, 6, 10, 94⟩,
  ⟨430, 170, 6, 10, 96⟩,
  ⟨430, 256, 8, 8, 48⟩,
  ⟨430, 258, 6, 8, 80⟩,
  ⟨430, 260, 6, 8, 80⟩,
  ⟨430, 264, 6, 8, 80⟩,
  ⟨430, 266, 6, 8, 96⟩,
  ⟨430, 288, 6, 8, 80⟩,
  ⟨430, 290, 6, 10, 94⟩,
  ⟨430, 292, 6, 10, 92⟩,
  ⟨430, 296, 6, 10, 94⟩,
  ⟨430, 298, 6, 10, 96⟩,
  ⟨430, 384, 6, 8, 80⟩,
  ⟨430, 386, 6, 10, 94⟩,
  ⟨430, 388, 6, 10, 92⟩,
  ⟨430, 392, 6, 10, 94⟩,
  ⟨430, 394, 6, 10, 96⟩,
  ⟨430, 416, 6, 10, 92⟩,
  ⟨430, 418, 6, 10, 94⟩,
  ⟨430, 420, 4, 10, 92⟩,
  ⟨430, 424, 6, 10, 94⟩,
  ⟨430, 426, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range430Keys : erdos1011PriceS10A5L5Range430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range430Domain 430 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range430Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 431) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range430Keys erdos1011PriceS10A5L5Range430Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range430
