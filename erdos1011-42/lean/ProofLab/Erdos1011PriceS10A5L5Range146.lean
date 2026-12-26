import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range146Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 10, 10, 30⟩,
  ⟨146, 16, 10, 10, 30⟩,
  ⟨146, 18, 10, 10, 40⟩,
  ⟨146, 128, 10, 10, 30⟩,
  ⟨146, 130, 10, 10, 40⟩,
  ⟨146, 144, 10, 10, 40⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 10, 10, 40⟩,
  ⟨147, 2, 10, 10, 40⟩,
  ⟨147, 16, 10, 10, 40⟩,
  ⟨147, 18, 10, 10, 60⟩,
  ⟨147, 128, 10, 10, 40⟩,
  ⟨147, 129, 10, 10, 60⟩,
  ⟨147, 130, 10, 10, 60⟩,
  ⟨147, 144, 10, 10, 60⟩,
  ⟨147, 146, 10, 10, 60⟩,
  ⟨148, 4, 10, 10, 30⟩,
  ⟨148, 16, 10, 10, 30⟩,
  ⟨148, 20, 10, 10, 40⟩,
  ⟨148, 128, 10, 10, 30⟩,
  ⟨148, 132, 10, 10, 40⟩,
  ⟨148, 144, 10, 10, 40⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 10, 10, 40⟩,
  ⟨149, 4, 10, 8, 40⟩,
  ⟨149, 5, 10, 10, 60⟩,
  ⟨149, 16, 10, 10, 40⟩,
  ⟨149, 20, 10, 10, 60⟩,
  ⟨149, 128, 10, 10, 40⟩,
  ⟨149, 129, 10, 10, 60⟩,
  ⟨149, 132, 10, 10, 60⟩,
  ⟨149, 133, 10, 10, 60⟩,
  ⟨149, 144, 10, 10, 60⟩,
  ⟨149, 148, 10, 10, 60⟩,
  ⟨150, 2, 10, 10, 40⟩,
  ⟨150, 4, 10, 10, 40⟩,
  ⟨150, 16, 10, 8, 40⟩,
  ⟨150, 18, 10, 10, 60⟩,
  ⟨150, 20, 10, 10, 60⟩,
  ⟨150, 128, 10, 10, 40⟩,
  ⟨150, 130, 10, 10, 60⟩,
  ⟨150, 132, 10, 10, 60⟩,
  ⟨150, 144, 10, 10, 60⟩,
  ⟨150, 146, 10, 10, 60⟩,
  ⟨150, 148, 10, 10, 60⟩,
  ⟨151, 1, 10, 10, 50⟩,
  ⟨151, 2, 10, 10, 50⟩,
  ⟨151, 4, 10, 8, 50⟩,
  ⟨151, 5, 10, 10, 80⟩,
  ⟨151, 16, 10, 8, 50⟩,
  ⟨151, 18, 10, 10, 80⟩,
  ⟨151, 20, 10, 10, 80⟩,
  ⟨151, 128, 10, 10, 50⟩,
  ⟨151, 129, 10, 10, 80⟩,
  ⟨151, 130, 10, 10, 80⟩,
  ⟨151, 132, 10, 10, 80⟩,
  ⟨151, 133, 8, 10, 90⟩,
  ⟨151, 144, 10, 10, 80⟩,
  ⟨151, 146, 8, 10, 90⟩,
  ⟨151, 148, 10, 10, 90⟩,
  ⟨152, 8, 10, 10, 30⟩,
  ⟨152, 16, 10, 10, 30⟩,
  ⟨152, 128, 10, 10, 30⟩,
  ⟨152, 136, 10, 10, 40⟩,
  ⟨152, 144, 10, 10, 40⟩,
  ⟨153, 1, 10, 10, 40⟩,
  ⟨153, 8, 10, 10, 40⟩,
  ⟨153, 9, 10, 10, 60⟩,
  ⟨153, 16, 10, 10, 40⟩,
  ⟨153, 128, 10, 10, 40⟩,
  ⟨153, 129, 10, 10, 60⟩,
  ⟨153, 136, 10, 10, 60⟩,
  ⟨153, 137, 10, 10, 60⟩,
  ⟨153, 144, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range146Keys : erdos1011PriceS10A5L5Range146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range146Domain 146 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range146Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range146Keys erdos1011PriceS10A5L5Range146Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range146
