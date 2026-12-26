import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range120Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 6, 6, 28⟩,
  ⟨120, 16, 6, 6, 28⟩,
  ⟨120, 32, 6, 6, 28⟩,
  ⟨120, 40, 6, 8, 42⟩,
  ⟨120, 48, 6, 8, 42⟩,
  ⟨120, 64, 6, 6, 28⟩,
  ⟨120, 72, 6, 8, 42⟩,
  ⟨120, 80, 6, 8, 42⟩,
  ⟨120, 96, 4, 8, 42⟩,
  ⟨120, 104, 4, 8, 46⟩,
  ⟨120, 112, 4, 8, 46⟩,
  ⟨121, 1, 6, 4, 30⟩,
  ⟨121, 8, 6, 4, 30⟩,
  ⟨121, 9, 4, 6, 48⟩,
  ⟨121, 16, 6, 6, 30⟩,
  ⟨121, 32, 6, 6, 30⟩,
  ⟨121, 33, 4, 6, 48⟩,
  ⟨121, 40, 4, 6, 48⟩,
  ⟨121, 41, 4, 6, 56⟩,
  ⟨121, 48, 4, 6, 48⟩,
  ⟨121, 64, 6, 6, 30⟩,
  ⟨121, 65, 4, 6, 48⟩,
  ⟨121, 72, 4, 6, 48⟩,
  ⟨121, 73, 4, 6, 56⟩,
  ⟨121, 80, 4, 6, 48⟩,
  ⟨121, 96, 4, 6, 48⟩,
  ⟨121, 97, 4, 8, 56⟩,
  ⟨121, 104, 4, 8, 56⟩,
  ⟨121, 105, 4, 8, 58⟩,
  ⟨121, 112, 3, 8, 56⟩,
  ⟨122, 2, 6, 2, 32⟩,
  ⟨122, 8, 6, 4, 34⟩,
  ⟨122, 10, 6, 4, 52⟩,
  ⟨122, 16, 6, 4, 34⟩,
  ⟨122, 18, 6, 4, 52⟩,
  ⟨122, 32, 6, 6, 34⟩,
  ⟨122, 34, 4, 6, 52⟩,
  ⟨122, 40, 4, 6, 52⟩,
  ⟨122, 42, 4, 6, 60⟩,
  ⟨122, 48, 4, 6, 52⟩,
  ⟨122, 50, 4, 6, 60⟩,
  ⟨122, 64, 6, 6, 34⟩,
  ⟨122, 66, 4, 6, 52⟩,
  ⟨122, 72, 4, 6, 52⟩,
  ⟨122, 74, 4, 6, 60⟩,
  ⟨122, 80, 4, 6, 52⟩,
  ⟨122, 82, 4, 6, 60⟩,
  ⟨122, 96, 4, 8, 46⟩,
  ⟨122, 98, 2, 8, 54⟩,
  ⟨122, 104, 2, 8, 52⟩,
  ⟨122, 106, 2, 8, 54⟩,
  ⟨122, 112, 2, 8, 52⟩,
  ⟨122, 114, 2, 8, 54⟩]

theorem erdos1011PriceS8L5Range120Keys : erdos1011PriceS8L5Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range120Domain 120 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range120Keys erdos1011PriceS8L5Range120Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range120
