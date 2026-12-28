import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range120Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 10, 10, 40⟩,
  ⟨120, 16, 10, 10, 40⟩,
  ⟨120, 32, 10, 10, 40⟩,
  ⟨120, 40, 10, 10, 60⟩,
  ⟨120, 48, 10, 10, 60⟩,
  ⟨120, 64, 10, 10, 40⟩,
  ⟨120, 72, 10, 10, 60⟩,
  ⟨120, 80, 10, 10, 60⟩,
  ⟨120, 96, 8, 10, 60⟩,
  ⟨120, 104, 8, 10, 58⟩,
  ⟨120, 112, 8, 10, 58⟩,
  ⟨121, 1, 10, 8, 50⟩,
  ⟨121, 8, 10, 8, 50⟩,
  ⟨121, 9, 8, 10, 80⟩,
  ⟨121, 16, 10, 10, 50⟩,
  ⟨121, 32, 10, 10, 50⟩,
  ⟨121, 33, 8, 10, 78⟩,
  ⟨121, 40, 8, 10, 78⟩,
  ⟨121, 41, 8, 10, 86⟩,
  ⟨121, 48, 8, 10, 76⟩,
  ⟨121, 64, 10, 10, 50⟩,
  ⟨121, 65, 8, 10, 78⟩,
  ⟨121, 72, 8, 10, 78⟩,
  ⟨121, 73, 8, 10, 86⟩,
  ⟨121, 80, 8, 10, 76⟩,
  ⟨121, 96, 8, 10, 76⟩,
  ⟨121, 97, 8, 10, 84⟩,
  ⟨121, 104, 8, 10, 84⟩,
  ⟨121, 105, 8, 10, 76⟩,
  ⟨121, 112, 8, 10, 82⟩,
  ⟨122, 2, 10, 6, 48⟩,
  ⟨122, 8, 10, 8, 50⟩,
  ⟨122, 10, 10, 8, 80⟩,
  ⟨122, 16, 10, 8, 50⟩,
  ⟨122, 18, 10, 8, 80⟩,
  ⟨122, 32, 10, 10, 50⟩,
  ⟨122, 34, 10, 10, 80⟩,
  ⟨122, 40, 8, 10, 80⟩,
  ⟨122, 42, 8, 10, 90⟩,
  ⟨122, 48, 8, 10, 80⟩,
  ⟨122, 50, 8, 10, 90⟩,
  ⟨122, 64, 10, 10, 50⟩,
  ⟨122, 66, 10, 10, 80⟩,
  ⟨122, 72, 8, 10, 80⟩,
  ⟨122, 74, 8, 10, 90⟩,
  ⟨122, 80, 8, 10, 80⟩,
  ⟨122, 82, 8, 10, 90⟩,
  ⟨122, 96, 8, 10, 72⟩,
  ⟨122, 98, 8, 10, 82⟩,
  ⟨122, 104, 6, 10, 80⟩,
  ⟨122, 106, 8, 10, 74⟩,
  ⟨122, 112, 6, 10, 80⟩,
  ⟨122, 114, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range120Keys : erdos1011PriceS10A5L5Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range120Domain 120 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range120Keys erdos1011PriceS10A5L5Range120Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range120
