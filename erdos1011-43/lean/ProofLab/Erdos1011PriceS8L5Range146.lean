import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range146Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 8, 6, 28⟩,
  ⟨146, 16, 8, 6, 28⟩,
  ⟨146, 18, 8, 8, 36⟩,
  ⟨146, 128, 6, 10, 26⟩,
  ⟨146, 130, 6, 10, 34⟩,
  ⟨146, 144, 6, 10, 34⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 8, 8, 32⟩,
  ⟨147, 2, 8, 6, 32⟩,
  ⟨147, 16, 8, 6, 32⟩,
  ⟨147, 18, 6, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 6, 8, 48⟩,
  ⟨147, 130, 6, 8, 48⟩,
  ⟨147, 144, 6, 8, 48⟩,
  ⟨147, 146, 6, 8, 52⟩,
  ⟨148, 4, 8, 6, 28⟩,
  ⟨148, 16, 8, 6, 28⟩,
  ⟨148, 20, 8, 8, 36⟩,
  ⟨148, 128, 6, 10, 26⟩,
  ⟨148, 132, 6, 10, 34⟩,
  ⟨148, 144, 6, 10, 34⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 8, 6, 34⟩,
  ⟨149, 4, 8, 4, 32⟩,
  ⟨149, 5, 8, 6, 50⟩,
  ⟨149, 16, 8, 6, 34⟩,
  ⟨149, 20, 8, 6, 50⟩,
  ⟨149, 128, 6, 8, 32⟩,
  ⟨149, 129, 6, 8, 46⟩,
  ⟨149, 132, 6, 8, 46⟩,
  ⟨149, 133, 6, 8, 50⟩,
  ⟨149, 144, 6, 8, 46⟩,
  ⟨149, 148, 6, 8, 50⟩,
  ⟨150, 2, 8, 6, 34⟩,
  ⟨150, 4, 8, 6, 34⟩,
  ⟨150, 16, 8, 4, 32⟩,
  ⟨150, 18, 8, 6, 50⟩,
  ⟨150, 20, 8, 6, 50⟩,
  ⟨150, 128, 6, 8, 32⟩,
  ⟨150, 130, 6, 8, 46⟩,
  ⟨150, 132, 6, 8, 46⟩,
  ⟨150, 144, 6, 8, 46⟩,
  ⟨150, 146, 6, 8, 50⟩,
  ⟨150, 148, 6, 8, 50⟩,
  ⟨151, 1, 6, 6, 36⟩,
  ⟨151, 2, 6, 6, 36⟩,
  ⟨151, 4, 6, 4, 36⟩,
  ⟨151, 5, 6, 6, 56⟩,
  ⟨151, 16, 6, 4, 36⟩,
  ⟨151, 18, 6, 6, 56⟩,
  ⟨151, 20, 6, 6, 56⟩,
  ⟨151, 128, 6, 6, 36⟩,
  ⟨151, 129, 4, 8, 56⟩,
  ⟨151, 130, 4, 8, 56⟩,
  ⟨151, 132, 6, 6, 56⟩,
  ⟨151, 133, 4, 8, 64⟩,
  ⟨151, 144, 6, 6, 56⟩,
  ⟨151, 146, 4, 8, 64⟩,
  ⟨151, 148, 6, 8, 66⟩,
  ⟨152, 8, 8, 8, 26⟩,
  ⟨152, 16, 8, 8, 26⟩,
  ⟨152, 128, 8, 8, 26⟩,
  ⟨152, 136, 6, 10, 36⟩,
  ⟨152, 144, 6, 10, 36⟩,
  ⟨153, 1, 8, 6, 32⟩,
  ⟨153, 8, 8, 6, 32⟩,
  ⟨153, 9, 6, 8, 48⟩,
  ⟨153, 16, 8, 8, 32⟩,
  ⟨153, 128, 8, 8, 32⟩,
  ⟨153, 129, 6, 8, 48⟩,
  ⟨153, 136, 6, 8, 48⟩,
  ⟨153, 137, 6, 8, 52⟩,
  ⟨153, 144, 6, 8, 48⟩]

theorem erdos1011PriceS8L5Range146Keys : erdos1011PriceS8L5Range146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range146Domain 146 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range146Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range146Keys erdos1011PriceS8L5Range146Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range146
