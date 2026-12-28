import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range146Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 10, 8, 30⟩,
  ⟨146, 16, 10, 8, 30⟩,
  ⟨146, 18, 10, 10, 40⟩,
  ⟨146, 128, 8, 10, 30⟩,
  ⟨146, 130, 8, 10, 38⟩,
  ⟨146, 144, 8, 10, 38⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 10, 10, 40⟩,
  ⟨147, 2, 10, 8, 40⟩,
  ⟨147, 16, 10, 8, 40⟩,
  ⟨147, 18, 8, 10, 60⟩,
  ⟨147, 128, 10, 10, 40⟩,
  ⟨147, 129, 8, 10, 56⟩,
  ⟨147, 130, 8, 10, 58⟩,
  ⟨147, 144, 8, 10, 58⟩,
  ⟨147, 146, 8, 10, 58⟩,
  ⟨148, 4, 10, 8, 30⟩,
  ⟨148, 16, 10, 8, 30⟩,
  ⟨148, 20, 10, 10, 40⟩,
  ⟨148, 128, 8, 10, 30⟩,
  ⟨148, 132, 8, 10, 38⟩,
  ⟨148, 144, 8, 10, 38⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 10, 8, 40⟩,
  ⟨149, 4, 10, 6, 38⟩,
  ⟨149, 5, 10, 8, 60⟩,
  ⟨149, 16, 10, 8, 40⟩,
  ⟨149, 20, 10, 8, 60⟩,
  ⟨149, 128, 8, 10, 38⟩,
  ⟨149, 129, 8, 10, 54⟩,
  ⟨149, 132, 8, 10, 56⟩,
  ⟨149, 133, 8, 10, 56⟩,
  ⟨149, 144, 8, 10, 54⟩,
  ⟨149, 148, 8, 10, 56⟩,
  ⟨150, 2, 10, 8, 40⟩,
  ⟨150, 4, 10, 8, 40⟩,
  ⟨150, 16, 10, 6, 38⟩,
  ⟨150, 18, 10, 8, 60⟩,
  ⟨150, 20, 10, 8, 60⟩,
  ⟨150, 128, 8, 10, 38⟩,
  ⟨150, 130, 8, 10, 54⟩,
  ⟨150, 132, 8, 10, 54⟩,
  ⟨150, 144, 8, 10, 56⟩,
  ⟨150, 146, 8, 10, 56⟩,
  ⟨150, 148, 8, 10, 56⟩,
  ⟨151, 1, 8, 8, 46⟩,
  ⟨151, 2, 8, 8, 46⟩,
  ⟨151, 4, 8, 6, 46⟩,
  ⟨151, 5, 8, 8, 72⟩,
  ⟨151, 16, 8, 6, 46⟩,
  ⟨151, 18, 8, 8, 72⟩,
  ⟨151, 20, 8, 8, 72⟩,
  ⟨151, 128, 8, 8, 46⟩,
  ⟨151, 129, 8, 10, 70⟩,
  ⟨151, 130, 8, 10, 70⟩,
  ⟨151, 132, 8, 8, 72⟩,
  ⟨151, 133, 6, 10, 80⟩,
  ⟨151, 144, 8, 8, 72⟩,
  ⟨151, 146, 6, 10, 80⟩,
  ⟨151, 148, 8, 10, 82⟩,
  ⟨152, 8, 10, 10, 30⟩,
  ⟨152, 16, 10, 10, 30⟩,
  ⟨152, 128, 10, 10, 30⟩,
  ⟨152, 136, 8, 10, 40⟩,
  ⟨152, 144, 8, 10, 40⟩,
  ⟨153, 1, 10, 8, 40⟩,
  ⟨153, 8, 10, 8, 40⟩,
  ⟨153, 9, 8, 10, 60⟩,
  ⟨153, 16, 10, 10, 40⟩,
  ⟨153, 128, 10, 10, 40⟩,
  ⟨153, 129, 8, 10, 58⟩,
  ⟨153, 136, 8, 10, 58⟩,
  ⟨153, 137, 8, 10, 58⟩,
  ⟨153, 144, 8, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range146Keys : erdos1011PriceS9A5L5Range146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range146Domain 146 8 := by decide +kernel

theorem erdos1011PriceS9A5L5Range146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range146Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range146Keys erdos1011PriceS9A5L5Range146Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range146
