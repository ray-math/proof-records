import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range154Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range154Table : List Erdos1011PriceWitness := [
  ⟨154, 2, 10, 8, 40⟩,
  ⟨154, 8, 10, 10, 40⟩,
  ⟨154, 10, 10, 10, 60⟩,
  ⟨154, 16, 10, 10, 40⟩,
  ⟨154, 18, 10, 10, 60⟩,
  ⟨154, 128, 10, 10, 40⟩,
  ⟨154, 130, 10, 10, 60⟩,
  ⟨154, 136, 10, 10, 60⟩,
  ⟨154, 138, 10, 10, 60⟩,
  ⟨154, 144, 10, 10, 60⟩,
  ⟨154, 146, 10, 10, 60⟩,
  ⟨155, 1, 10, 10, 50⟩,
  ⟨155, 2, 10, 8, 50⟩,
  ⟨155, 8, 10, 8, 50⟩,
  ⟨155, 9, 10, 10, 80⟩,
  ⟨155, 10, 10, 10, 80⟩,
  ⟨155, 16, 10, 10, 50⟩,
  ⟨155, 18, 10, 10, 80⟩,
  ⟨155, 128, 10, 10, 50⟩,
  ⟨155, 129, 10, 10, 80⟩,
  ⟨155, 130, 10, 10, 80⟩,
  ⟨155, 136, 10, 10, 80⟩,
  ⟨155, 137, 8, 10, 90⟩,
  ⟨155, 138, 10, 10, 90⟩,
  ⟨155, 144, 10, 10, 80⟩,
  ⟨155, 146, 8, 10, 90⟩,
  ⟨156, 4, 10, 10, 40⟩,
  ⟨156, 8, 10, 10, 40⟩,
  ⟨156, 16, 10, 10, 40⟩,
  ⟨156, 20, 10, 10, 60⟩,
  ⟨156, 128, 10, 10, 40⟩,
  ⟨156, 132, 10, 10, 60⟩,
  ⟨156, 136, 10, 10, 60⟩,
  ⟨156, 144, 10, 10, 60⟩,
  ⟨156, 148, 10, 10, 60⟩,
  ⟨157, 1, 10, 8, 50⟩,
  ⟨157, 4, 10, 8, 50⟩,
  ⟨157, 5, 10, 10, 80⟩,
  ⟨157, 8, 10, 10, 50⟩,
  ⟨157, 9, 10, 10, 80⟩,
  ⟨157, 16, 10, 10, 50⟩,
  ⟨157, 20, 10, 10, 80⟩,
  ⟨157, 128, 10, 10, 50⟩,
  ⟨157, 129, 10, 10, 80⟩,
  ⟨157, 132, 10, 10, 80⟩,
  ⟨157, 133, 10, 10, 90⟩,
  ⟨157, 136, 10, 10, 80⟩,
  ⟨157, 137, 8, 10, 90⟩,
  ⟨157, 144, 10, 10, 80⟩,
  ⟨157, 148, 8, 10, 90⟩,
  ⟨158, 2, 10, 8, 50⟩,
  ⟨158, 4, 10, 10, 50⟩,
  ⟨158, 8, 10, 10, 50⟩,
  ⟨158, 10, 10, 10, 80⟩,
  ⟨158, 16, 10, 8, 50⟩,
  ⟨158, 18, 10, 10, 80⟩,
  ⟨158, 20, 10, 10, 80⟩,
  ⟨158, 128, 10, 10, 50⟩,
  ⟨158, 130, 10, 10, 80⟩,
  ⟨158, 132, 10, 10, 80⟩,
  ⟨158, 136, 10, 10, 80⟩,
  ⟨158, 138, 8, 10, 90⟩,
  ⟨158, 144, 10, 10, 80⟩,
  ⟨158, 146, 10, 10, 90⟩,
  ⟨158, 148, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L5Range154Keys : erdos1011PriceS10A5L5Range154Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range154Domain 154 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range154Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range154Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range154 {R J : Nat}
    (hR : 154 ≤ R ∧ R < 159) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range154Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range154Keys erdos1011PriceS10A5L5Range154Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range154
