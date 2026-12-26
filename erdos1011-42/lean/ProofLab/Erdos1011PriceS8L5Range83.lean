import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range83Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 8, 8, 32⟩,
  ⟨83, 2, 8, 6, 32⟩,
  ⟨83, 16, 8, 6, 32⟩,
  ⟨83, 18, 6, 8, 48⟩,
  ⟨83, 64, 8, 8, 32⟩,
  ⟨83, 65, 6, 8, 48⟩,
  ⟨83, 66, 6, 8, 48⟩,
  ⟨83, 80, 6, 8, 48⟩,
  ⟨83, 82, 6, 8, 52⟩,
  ⟨84, 4, 8, 6, 28⟩,
  ⟨84, 16, 8, 6, 28⟩,
  ⟨84, 20, 8, 8, 36⟩,
  ⟨84, 64, 6, 10, 26⟩,
  ⟨84, 68, 6, 10, 34⟩,
  ⟨84, 80, 6, 10, 34⟩,
  ⟨84, 84, 0, 10, 30⟩,
  ⟨85, 1, 8, 6, 34⟩,
  ⟨85, 4, 8, 4, 32⟩,
  ⟨85, 5, 8, 6, 50⟩,
  ⟨85, 16, 8, 6, 34⟩,
  ⟨85, 20, 8, 6, 50⟩,
  ⟨85, 64, 6, 8, 32⟩,
  ⟨85, 65, 6, 8, 46⟩,
  ⟨85, 68, 6, 8, 46⟩,
  ⟨85, 69, 6, 8, 50⟩,
  ⟨85, 80, 6, 8, 46⟩,
  ⟨85, 84, 6, 8, 50⟩,
  ⟨86, 2, 8, 6, 34⟩,
  ⟨86, 4, 8, 6, 34⟩,
  ⟨86, 16, 8, 4, 32⟩,
  ⟨86, 18, 8, 6, 50⟩,
  ⟨86, 20, 8, 6, 50⟩,
  ⟨86, 64, 6, 8, 32⟩,
  ⟨86, 66, 6, 8, 46⟩,
  ⟨86, 68, 6, 8, 46⟩,
  ⟨86, 80, 6, 8, 46⟩,
  ⟨86, 82, 6, 8, 50⟩,
  ⟨86, 84, 6, 8, 50⟩,
  ⟨87, 1, 6, 6, 36⟩,
  ⟨87, 2, 6, 6, 36⟩,
  ⟨87, 4, 6, 4, 36⟩,
  ⟨87, 5, 6, 6, 56⟩,
  ⟨87, 16, 6, 4, 36⟩,
  ⟨87, 18, 6, 6, 56⟩,
  ⟨87, 20, 6, 6, 56⟩,
  ⟨87, 64, 6, 6, 36⟩,
  ⟨87, 65, 4, 8, 56⟩,
  ⟨87, 66, 4, 8, 56⟩,
  ⟨87, 68, 6, 6, 56⟩,
  ⟨87, 69, 4, 8, 64⟩,
  ⟨87, 80, 6, 6, 56⟩,
  ⟨87, 82, 4, 8, 64⟩,
  ⟨87, 84, 6, 8, 66⟩,
  ⟨88, 8, 8, 8, 26⟩,
  ⟨88, 16, 8, 8, 26⟩,
  ⟨88, 64, 8, 8, 26⟩,
  ⟨88, 72, 6, 10, 36⟩,
  ⟨88, 80, 6, 10, 36⟩,
  ⟨89, 1, 8, 6, 32⟩,
  ⟨89, 8, 8, 6, 32⟩,
  ⟨89, 9, 6, 8, 48⟩,
  ⟨89, 16, 8, 8, 32⟩,
  ⟨89, 64, 8, 8, 32⟩,
  ⟨89, 65, 6, 8, 48⟩,
  ⟨89, 72, 6, 8, 48⟩,
  ⟨89, 73, 6, 8, 52⟩,
  ⟨89, 80, 6, 8, 48⟩,
  ⟨90, 2, 8, 4, 32⟩,
  ⟨90, 8, 8, 6, 34⟩,
  ⟨90, 10, 8, 6, 50⟩,
  ⟨90, 16, 8, 6, 34⟩,
  ⟨90, 18, 8, 6, 50⟩,
  ⟨90, 64, 6, 8, 32⟩,
  ⟨90, 66, 6, 8, 46⟩,
  ⟨90, 72, 6, 8, 46⟩,
  ⟨90, 74, 6, 8, 50⟩,
  ⟨90, 80, 6, 8, 46⟩,
  ⟨90, 82, 6, 8, 50⟩]

theorem erdos1011PriceS8L5Range83Keys : erdos1011PriceS8L5Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range83Domain 83 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range83Keys erdos1011PriceS8L5Range83Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range83
