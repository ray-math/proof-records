import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange146Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 10, 8, 34⟩,
  ⟨146, 16, 10, 8, 34⟩,
  ⟨146, 18, 10, 10, 44⟩,
  ⟨146, 128, 8, 12, 32⟩,
  ⟨146, 130, 8, 12, 42⟩,
  ⟨146, 144, 8, 12, 42⟩,
  ⟨146, 146, 0, 12, 36⟩,
  ⟨147, 1, 10, 10, 40⟩,
  ⟨147, 2, 10, 8, 40⟩,
  ⟨147, 16, 10, 8, 40⟩,
  ⟨147, 18, 8, 10, 60⟩,
  ⟨147, 128, 10, 10, 40⟩,
  ⟨147, 129, 8, 10, 60⟩,
  ⟨147, 130, 8, 10, 60⟩,
  ⟨147, 144, 8, 10, 60⟩,
  ⟨147, 146, 8, 10, 64⟩,
  ⟨148, 4, 10, 8, 34⟩,
  ⟨148, 16, 10, 8, 34⟩,
  ⟨148, 20, 10, 10, 44⟩,
  ⟨148, 128, 8, 12, 32⟩,
  ⟨148, 132, 8, 12, 42⟩,
  ⟨148, 144, 8, 12, 42⟩,
  ⟨148, 148, 0, 12, 36⟩,
  ⟨149, 1, 10, 8, 42⟩,
  ⟨149, 4, 10, 6, 40⟩,
  ⟨149, 5, 10, 8, 62⟩,
  ⟨149, 16, 10, 8, 42⟩,
  ⟨149, 20, 10, 8, 62⟩,
  ⟨149, 128, 8, 10, 40⟩,
  ⟨149, 129, 8, 10, 58⟩,
  ⟨149, 132, 8, 10, 58⟩,
  ⟨149, 133, 8, 10, 62⟩,
  ⟨149, 144, 8, 10, 58⟩,
  ⟨149, 148, 8, 10, 62⟩,
  ⟨150, 2, 10, 8, 42⟩,
  ⟨150, 4, 10, 8, 42⟩,
  ⟨150, 16, 10, 6, 40⟩,
  ⟨150, 18, 10, 8, 62⟩,
  ⟨150, 20, 10, 8, 62⟩,
  ⟨150, 128, 8, 10, 40⟩,
  ⟨150, 130, 8, 10, 58⟩,
  ⟨150, 132, 8, 10, 58⟩,
  ⟨150, 144, 8, 10, 58⟩,
  ⟨150, 146, 8, 10, 62⟩,
  ⟨150, 148, 8, 10, 62⟩,
  ⟨151, 1, 8, 8, 46⟩,
  ⟨151, 2, 8, 8, 46⟩,
  ⟨151, 4, 8, 6, 46⟩,
  ⟨151, 5, 8, 8, 72⟩,
  ⟨151, 16, 8, 6, 46⟩,
  ⟨151, 18, 8, 8, 72⟩,
  ⟨151, 20, 8, 8, 72⟩,
  ⟨151, 128, 8, 8, 46⟩,
  ⟨151, 129, 8, 10, 72⟩,
  ⟨151, 130, 8, 10, 72⟩,
  ⟨151, 132, 8, 8, 72⟩,
  ⟨151, 133, 6, 10, 84⟩,
  ⟨151, 144, 8, 8, 72⟩,
  ⟨151, 146, 6, 10, 84⟩,
  ⟨151, 148, 8, 10, 84⟩,
  ⟨152, 8, 10, 10, 32⟩,
  ⟨152, 16, 10, 10, 32⟩,
  ⟨152, 128, 10, 10, 32⟩,
  ⟨152, 136, 8, 12, 44⟩,
  ⟨152, 144, 8, 12, 44⟩,
  ⟨153, 1, 10, 8, 40⟩,
  ⟨153, 8, 10, 8, 40⟩,
  ⟨153, 9, 8, 10, 60⟩,
  ⟨153, 16, 10, 10, 40⟩,
  ⟨153, 128, 10, 10, 40⟩,
  ⟨153, 129, 8, 10, 60⟩,
  ⟨153, 136, 8, 10, 60⟩,
  ⟨153, 137, 8, 10, 64⟩,
  ⟨153, 144, 8, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange146Keys : erdos1011PriceS9A6L5EdgeRange146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange146Domain 146 8 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange146Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange146Keys erdos1011PriceS9A6L5EdgeRange146Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange146
