import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange146Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 10, 10, 64⟩,
  ⟨146, 16, 10, 10, 64⟩,
  ⟨146, 18, 10, 12, 74⟩,
  ⟨146, 128, 10, 14, 38⟩,
  ⟨146, 130, 10, 14, 50⟩,
  ⟨146, 144, 10, 14, 50⟩,
  ⟨146, 146, 0, 14, 42⟩,
  ⟨147, 1, 10, 12, 50⟩,
  ⟨147, 2, 10, 10, 52⟩,
  ⟨147, 16, 10, 10, 52⟩,
  ⟨147, 18, 10, 12, 72⟩,
  ⟨147, 128, 10, 12, 50⟩,
  ⟨147, 129, 10, 12, 72⟩,
  ⟨147, 130, 10, 12, 72⟩,
  ⟨147, 144, 10, 12, 72⟩,
  ⟨147, 146, 10, 12, 76⟩,
  ⟨148, 4, 10, 10, 64⟩,
  ⟨148, 16, 10, 10, 64⟩,
  ⟨148, 20, 10, 12, 74⟩,
  ⟨148, 128, 10, 14, 38⟩,
  ⟨148, 132, 10, 14, 50⟩,
  ⟨148, 144, 10, 14, 50⟩,
  ⟨148, 148, 0, 14, 42⟩,
  ⟨149, 1, 10, 10, 60⟩,
  ⟨149, 4, 10, 8, 60⟩,
  ⟨149, 5, 10, 10, 82⟩,
  ⟨149, 16, 10, 10, 60⟩,
  ⟨149, 20, 10, 10, 82⟩,
  ⟨149, 128, 10, 12, 48⟩,
  ⟨149, 129, 10, 12, 70⟩,
  ⟨149, 132, 10, 12, 70⟩,
  ⟨149, 133, 10, 12, 74⟩,
  ⟨149, 144, 10, 12, 70⟩,
  ⟨149, 148, 10, 12, 74⟩,
  ⟨150, 2, 10, 10, 60⟩,
  ⟨150, 4, 10, 10, 60⟩,
  ⟨150, 16, 10, 8, 60⟩,
  ⟨150, 18, 10, 10, 82⟩,
  ⟨150, 20, 10, 10, 82⟩,
  ⟨150, 128, 10, 12, 48⟩,
  ⟨150, 130, 10, 12, 70⟩,
  ⟨150, 132, 10, 12, 70⟩,
  ⟨150, 144, 10, 12, 70⟩,
  ⟨150, 146, 10, 12, 74⟩,
  ⟨150, 148, 10, 12, 74⟩,
  ⟨151, 1, 10, 10, 56⟩,
  ⟨151, 2, 10, 10, 56⟩,
  ⟨151, 4, 10, 8, 56⟩,
  ⟨151, 5, 10, 10, 88⟩,
  ⟨151, 16, 10, 8, 56⟩,
  ⟨151, 18, 10, 10, 88⟩,
  ⟨151, 20, 10, 10, 88⟩,
  ⟨151, 128, 10, 10, 56⟩,
  ⟨151, 129, 10, 12, 88⟩,
  ⟨151, 130, 10, 12, 88⟩,
  ⟨151, 132, 10, 10, 88⟩,
  ⟨151, 133, 10, 12, 102⟩,
  ⟨151, 144, 10, 10, 88⟩,
  ⟨151, 146, 10, 12, 102⟩,
  ⟨151, 148, 10, 12, 102⟩,
  ⟨152, 8, 10, 12, 54⟩,
  ⟨152, 16, 10, 12, 54⟩,
  ⟨152, 128, 10, 12, 42⟩,
  ⟨152, 136, 10, 14, 52⟩,
  ⟨152, 144, 10, 14, 52⟩,
  ⟨153, 1, 10, 10, 52⟩,
  ⟨153, 8, 10, 10, 52⟩,
  ⟨153, 9, 10, 12, 72⟩,
  ⟨153, 16, 10, 12, 50⟩,
  ⟨153, 128, 10, 12, 50⟩,
  ⟨153, 129, 10, 12, 72⟩,
  ⟨153, 136, 10, 12, 72⟩,
  ⟨153, 137, 10, 12, 76⟩,
  ⟨153, 144, 10, 12, 72⟩]

theorem erdos1011PriceS10A7L5EdgeRange146Keys : erdos1011PriceS10A7L5EdgeRange146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange146Domain 146 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange146Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange146Keys erdos1011PriceS10A7L5EdgeRange146Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange146
