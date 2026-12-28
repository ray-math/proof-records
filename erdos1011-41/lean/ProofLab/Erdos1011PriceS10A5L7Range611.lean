import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range611Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range611Table : List Erdos1011PriceWitness := [
  ⟨611, 1, 8, 8, 46⟩,
  ⟨611, 2, 8, 8, 46⟩,
  ⟨611, 32, 8, 8, 46⟩,
  ⟨611, 33, 8, 10, 72⟩,
  ⟨611, 34, 8, 8, 72⟩,
  ⟨611, 64, 8, 8, 46⟩,
  ⟨611, 66, 8, 10, 72⟩,
  ⟨611, 512, 8, 8, 46⟩,
  ⟨611, 513, 8, 10, 70⟩,
  ⟨611, 514, 8, 10, 72⟩,
  ⟨611, 544, 8, 10, 72⟩,
  ⟨611, 545, 8, 10, 80⟩,
  ⟨611, 546, 8, 10, 82⟩,
  ⟨611, 576, 8, 10, 70⟩,
  ⟨611, 578, 8, 10, 80⟩,
  ⟨612, 4, 10, 8, 40⟩,
  ⟨612, 32, 10, 10, 40⟩,
  ⟨612, 36, 10, 10, 60⟩,
  ⟨612, 64, 10, 10, 40⟩,
  ⟨612, 68, 10, 10, 60⟩,
  ⟨612, 512, 10, 10, 40⟩,
  ⟨612, 516, 8, 10, 60⟩,
  ⟨612, 544, 8, 10, 58⟩,
  ⟨612, 548, 8, 10, 58⟩,
  ⟨612, 576, 8, 10, 58⟩,
  ⟨612, 580, 8, 10, 58⟩,
  ⟨613, 1, 10, 8, 48⟩,
  ⟨613, 4, 10, 6, 48⟩,
  ⟨613, 5, 8, 8, 76⟩,
  ⟨613, 32, 8, 8, 50⟩,
  ⟨613, 33, 8, 8, 76⟩,
  ⟨613, 36, 8, 8, 74⟩,
  ⟨613, 37, 8, 10, 86⟩,
  ⟨613, 64, 8, 10, 48⟩,
  ⟨613, 68, 8, 10, 74⟩,
  ⟨613, 512, 8, 10, 48⟩,
  ⟨613, 513, 8, 10, 74⟩,
  ⟨613, 516, 8, 10, 74⟩,
  ⟨613, 517, 8, 10, 84⟩,
  ⟨613, 544, 8, 10, 72⟩,
  ⟨613, 545, 8, 10, 82⟩,
  ⟨613, 548, 8, 10, 82⟩,
  ⟨613, 549, 8, 10, 76⟩,
  ⟨613, 576, 8, 10, 70⟩,
  ⟨613, 580, 8, 10, 80⟩,
  ⟨614, 2, 8, 8, 48⟩,
  ⟨614, 4, 8, 8, 48⟩,
  ⟨614, 32, 8, 8, 48⟩,
  ⟨614, 34, 8, 8, 74⟩,
  ⟨614, 36, 8, 10, 72⟩,
  ⟨614, 64, 8, 8, 48⟩,
  ⟨614, 66, 8, 8, 76⟩,
  ⟨614, 68, 8, 8, 74⟩,
  ⟨614, 512, 8, 10, 46⟩,
  ⟨614, 514, 8, 10, 72⟩,
  ⟨614, 516, 8, 10, 70⟩,
  ⟨614, 544, 8, 10, 70⟩,
  ⟨614, 546, 8, 10, 80⟩,
  ⟨614, 548, 6, 10, 74⟩,
  ⟨614, 576, 8, 10, 72⟩,
  ⟨614, 578, 8, 10, 82⟩,
  ⟨614, 580, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range611Keys : erdos1011PriceS10A5L7Range611Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range611Domain 611 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range611Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range611Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range611 {R J : Nat}
    (hR : 611 ≤ R ∧ R < 615) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range611Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range611Keys erdos1011PriceS10A5L7Range611Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range611
