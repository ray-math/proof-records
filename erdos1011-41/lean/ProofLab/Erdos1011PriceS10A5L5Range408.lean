import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range408Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range408Table : List Erdos1011PriceWitness := [
  ⟨408, 8, 10, 10, 40⟩,
  ⟨408, 16, 10, 10, 40⟩,
  ⟨408, 128, 10, 10, 40⟩,
  ⟨408, 136, 10, 10, 60⟩,
  ⟨408, 144, 10, 10, 60⟩,
  ⟨408, 256, 10, 10, 40⟩,
  ⟨408, 264, 10, 10, 60⟩,
  ⟨408, 272, 10, 10, 60⟩,
  ⟨408, 384, 8, 10, 60⟩,
  ⟨408, 392, 8, 10, 58⟩,
  ⟨408, 400, 8, 10, 58⟩,
  ⟨409, 1, 10, 8, 50⟩,
  ⟨409, 8, 10, 8, 50⟩,
  ⟨409, 9, 8, 10, 80⟩,
  ⟨409, 16, 10, 10, 50⟩,
  ⟨409, 128, 10, 10, 50⟩,
  ⟨409, 129, 8, 10, 78⟩,
  ⟨409, 136, 8, 10, 78⟩,
  ⟨409, 137, 8, 10, 86⟩,
  ⟨409, 144, 8, 10, 76⟩,
  ⟨409, 256, 10, 10, 50⟩,
  ⟨409, 257, 8, 10, 78⟩,
  ⟨409, 264, 8, 10, 78⟩,
  ⟨409, 265, 8, 10, 86⟩,
  ⟨409, 272, 8, 10, 76⟩,
  ⟨409, 384, 8, 10, 76⟩,
  ⟨409, 385, 8, 10, 84⟩,
  ⟨409, 392, 8, 10, 84⟩,
  ⟨409, 393, 8, 10, 76⟩,
  ⟨409, 400, 8, 10, 82⟩,
  ⟨410, 2, 10, 6, 48⟩,
  ⟨410, 8, 10, 8, 50⟩,
  ⟨410, 10, 10, 8, 80⟩,
  ⟨410, 16, 10, 8, 50⟩,
  ⟨410, 18, 10, 8, 80⟩,
  ⟨410, 128, 10, 10, 50⟩,
  ⟨410, 130, 10, 10, 80⟩,
  ⟨410, 136, 8, 10, 80⟩,
  ⟨410, 138, 8, 10, 90⟩,
  ⟨410, 144, 8, 10, 80⟩,
  ⟨410, 146, 8, 10, 90⟩,
  ⟨410, 256, 10, 10, 50⟩,
  ⟨410, 258, 10, 10, 80⟩,
  ⟨410, 264, 8, 10, 80⟩,
  ⟨410, 266, 8, 10, 90⟩,
  ⟨410, 272, 8, 10, 80⟩,
  ⟨410, 274, 8, 10, 90⟩,
  ⟨410, 384, 8, 10, 72⟩,
  ⟨410, 386, 8, 10, 82⟩,
  ⟨410, 392, 6, 10, 80⟩,
  ⟨410, 394, 8, 10, 74⟩,
  ⟨410, 400, 6, 10, 80⟩,
  ⟨410, 402, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range408Keys : erdos1011PriceS10A5L5Range408Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range408Domain 408 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range408Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range408Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range408 {R J : Nat}
    (hR : 408 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range408Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range408Keys erdos1011PriceS10A5L5Range408Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range408
