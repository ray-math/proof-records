import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range100Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range100Table : List Erdos1011PriceWitness := [
  ⟨100, 4, 10, 10, 30⟩,
  ⟨100, 32, 10, 10, 30⟩,
  ⟨100, 36, 10, 10, 40⟩,
  ⟨100, 64, 10, 10, 30⟩,
  ⟨100, 68, 10, 10, 40⟩,
  ⟨101, 1, 10, 10, 40⟩,
  ⟨101, 4, 10, 8, 40⟩,
  ⟨101, 5, 10, 10, 60⟩,
  ⟨101, 32, 10, 10, 40⟩,
  ⟨101, 33, 10, 10, 60⟩,
  ⟨101, 36, 10, 10, 60⟩,
  ⟨101, 37, 10, 10, 60⟩,
  ⟨101, 64, 10, 10, 40⟩,
  ⟨101, 68, 10, 10, 60⟩,
  ⟨102, 2, 10, 10, 40⟩,
  ⟨102, 4, 10, 10, 40⟩,
  ⟨102, 32, 10, 10, 40⟩,
  ⟨102, 34, 10, 10, 60⟩,
  ⟨102, 36, 8, 10, 60⟩,
  ⟨102, 64, 10, 10, 40⟩,
  ⟨102, 66, 10, 10, 60⟩,
  ⟨102, 68, 10, 10, 60⟩,
  ⟨103, 1, 10, 10, 50⟩,
  ⟨103, 2, 10, 10, 50⟩,
  ⟨103, 4, 10, 8, 50⟩,
  ⟨103, 5, 8, 10, 78⟩,
  ⟨103, 32, 10, 8, 50⟩,
  ⟨103, 33, 8, 10, 78⟩,
  ⟨103, 34, 8, 10, 78⟩,
  ⟨103, 36, 8, 10, 80⟩,
  ⟨103, 37, 8, 10, 86⟩,
  ⟨103, 64, 10, 10, 50⟩,
  ⟨103, 66, 8, 10, 76⟩,
  ⟨103, 68, 8, 10, 78⟩,
  ⟨104, 8, 10, 10, 30⟩,
  ⟨104, 32, 10, 10, 30⟩,
  ⟨104, 40, 10, 10, 40⟩,
  ⟨104, 64, 10, 10, 30⟩,
  ⟨104, 72, 10, 10, 40⟩,
  ⟨105, 1, 10, 10, 40⟩,
  ⟨105, 8, 10, 8, 40⟩,
  ⟨105, 9, 10, 10, 60⟩,
  ⟨105, 32, 10, 10, 40⟩,
  ⟨105, 33, 10, 10, 60⟩,
  ⟨105, 40, 10, 10, 60⟩,
  ⟨105, 41, 10, 10, 60⟩,
  ⟨105, 64, 10, 10, 40⟩,
  ⟨105, 72, 10, 10, 60⟩,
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
  ⟨107, 1, 10, 10, 50⟩,
  ⟨107, 2, 10, 8, 50⟩,
  ⟨107, 8, 10, 6, 48⟩,
  ⟨107, 9, 10, 10, 80⟩,
  ⟨107, 10, 10, 8, 80⟩,
  ⟨107, 32, 10, 8, 50⟩,
  ⟨107, 33, 8, 10, 80⟩,
  ⟨107, 34, 10, 10, 80⟩,
  ⟨107, 40, 10, 8, 80⟩,
  ⟨107, 41, 8, 10, 90⟩,
  ⟨107, 42, 10, 10, 90⟩,
  ⟨107, 64, 10, 10, 50⟩,
  ⟨107, 66, 8, 10, 80⟩,
  ⟨107, 72, 10, 10, 80⟩,
  ⟨107, 74, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L7Range100Keys : erdos1011PriceS10A5L7Range100Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range100Domain 100 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range100Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range100Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range100 {R J : Nat}
    (hR : 100 ≤ R ∧ R < 108) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range100Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range100Keys erdos1011PriceS10A5L7Range100Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range100
