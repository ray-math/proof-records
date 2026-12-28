import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range104Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range104Table : List Erdos1011PriceWitness := [
  ⟨104, 8, 10, 10, 30⟩,
  ⟨104, 32, 10, 10, 30⟩,
  ⟨104, 40, 10, 10, 40⟩,
  ⟨104, 64, 10, 10, 30⟩,
  ⟨104, 72, 10, 10, 40⟩,
  ⟨104, 96, 8, 10, 40⟩,
  ⟨104, 104, 0, 10, 30⟩,
  ⟨105, 1, 10, 8, 40⟩,
  ⟨105, 8, 10, 8, 40⟩,
  ⟨105, 9, 10, 10, 60⟩,
  ⟨105, 32, 10, 10, 40⟩,
  ⟨105, 33, 10, 10, 60⟩,
  ⟨105, 40, 10, 10, 60⟩,
  ⟨105, 41, 10, 10, 60⟩,
  ⟨105, 64, 10, 10, 40⟩,
  ⟨105, 65, 10, 10, 60⟩,
  ⟨105, 72, 10, 10, 60⟩,
  ⟨105, 73, 10, 10, 60⟩,
  ⟨105, 96, 8, 10, 56⟩,
  ⟨105, 97, 8, 10, 56⟩,
  ⟨105, 104, 8, 10, 56⟩,
  ⟨105, 105, 0, 10, 40⟩,
  ⟨106, 2, 10, 8, 40⟩,
  ⟨106, 8, 10, 8, 40⟩,
  ⟨106, 10, 10, 10, 60⟩,
  ⟨106, 32, 10, 10, 40⟩,
  ⟨106, 34, 10, 10, 60⟩,
  ⟨106, 40, 10, 10, 60⟩,
  ⟨106, 42, 10, 10, 60⟩,
  ⟨106, 64, 10, 10, 40⟩,
  ⟨106, 66, 10, 10, 60⟩,
  ⟨106, 72, 10, 10, 60⟩,
  ⟨106, 74, 10, 10, 60⟩,
  ⟨106, 96, 8, 10, 56⟩,
  ⟨106, 98, 8, 10, 56⟩,
  ⟨106, 104, 8, 10, 56⟩,
  ⟨106, 106, 0, 10, 40⟩,
  ⟨107, 1, 10, 8, 50⟩,
  ⟨107, 2, 10, 8, 50⟩,
  ⟨107, 8, 10, 6, 48⟩,
  ⟨107, 9, 10, 8, 80⟩,
  ⟨107, 10, 10, 8, 80⟩,
  ⟨107, 32, 10, 10, 50⟩,
  ⟨107, 33, 8, 10, 80⟩,
  ⟨107, 34, 8, 10, 80⟩,
  ⟨107, 40, 10, 10, 80⟩,
  ⟨107, 41, 8, 10, 90⟩,
  ⟨107, 42, 8, 10, 90⟩,
  ⟨107, 64, 10, 10, 50⟩,
  ⟨107, 65, 8, 10, 80⟩,
  ⟨107, 66, 8, 10, 80⟩,
  ⟨107, 72, 10, 10, 80⟩,
  ⟨107, 73, 8, 10, 90⟩,
  ⟨107, 74, 8, 10, 90⟩,
  ⟨107, 96, 8, 10, 72⟩,
  ⟨107, 97, 6, 10, 80⟩,
  ⟨107, 98, 6, 10, 80⟩,
  ⟨107, 104, 8, 10, 82⟩,
  ⟨107, 105, 8, 10, 74⟩,
  ⟨107, 106, 8, 10, 74⟩,
  ⟨108, 4, 10, 10, 40⟩,
  ⟨108, 8, 10, 10, 40⟩,
  ⟨108, 32, 10, 10, 40⟩,
  ⟨108, 36, 10, 10, 60⟩,
  ⟨108, 40, 10, 10, 60⟩,
  ⟨108, 64, 10, 10, 40⟩,
  ⟨108, 68, 10, 10, 60⟩,
  ⟨108, 72, 10, 10, 60⟩,
  ⟨108, 96, 8, 10, 60⟩,
  ⟨108, 100, 8, 10, 58⟩,
  ⟨108, 104, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range104Keys : erdos1011PriceS10A5L5Range104Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range104Domain 104 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range104Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range104Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range104 {R J : Nat}
    (hR : 104 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range104Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range104Keys erdos1011PriceS10A5L5Range104Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range104
