import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range152Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range152Table : List Erdos1011PriceWitness := [
  ⟨152, 8, 8, 8, 26⟩,
  ⟨152, 16, 8, 8, 26⟩,
  ⟨152, 128, 8, 8, 26⟩,
  ⟨152, 136, 8, 10, 36⟩,
  ⟨152, 144, 8, 10, 36⟩,
  ⟨153, 1, 8, 6, 32⟩,
  ⟨153, 8, 8, 8, 32⟩,
  ⟨153, 9, 8, 8, 48⟩,
  ⟨153, 16, 8, 8, 32⟩,
  ⟨153, 17, 8, 8, 48⟩,
  ⟨153, 128, 8, 8, 32⟩,
  ⟨153, 129, 6, 8, 50⟩,
  ⟨153, 136, 6, 8, 50⟩,
  ⟨153, 137, 6, 10, 52⟩,
  ⟨153, 144, 6, 8, 50⟩,
  ⟨153, 145, 6, 10, 52⟩,
  ⟨154, 2, 8, 6, 32⟩,
  ⟨154, 8, 8, 6, 34⟩,
  ⟨154, 10, 8, 8, 50⟩,
  ⟨154, 16, 8, 8, 34⟩,
  ⟨154, 18, 8, 8, 50⟩,
  ⟨154, 128, 6, 8, 34⟩,
  ⟨154, 130, 6, 8, 48⟩,
  ⟨154, 136, 6, 8, 48⟩,
  ⟨154, 138, 6, 10, 52⟩,
  ⟨154, 144, 6, 10, 46⟩,
  ⟨154, 146, 6, 10, 50⟩,
  ⟨155, 1, 6, 6, 38⟩,
  ⟨155, 2, 6, 6, 38⟩,
  ⟨155, 8, 6, 6, 38⟩,
  ⟨155, 9, 6, 6, 58⟩,
  ⟨155, 10, 6, 6, 60⟩,
  ⟨155, 16, 6, 6, 38⟩,
  ⟨155, 17, 6, 8, 56⟩,
  ⟨155, 18, 6, 6, 58⟩,
  ⟨155, 128, 6, 8, 36⟩,
  ⟨155, 129, 6, 8, 56⟩,
  ⟨155, 130, 6, 8, 56⟩,
  ⟨155, 136, 6, 8, 56⟩,
  ⟨155, 137, 4, 8, 66⟩,
  ⟨155, 138, 6, 8, 68⟩,
  ⟨155, 144, 6, 8, 56⟩,
  ⟨155, 145, 4, 8, 62⟩,
  ⟨155, 146, 4, 8, 66⟩,
  ⟨156, 4, 8, 6, 32⟩,
  ⟨156, 8, 8, 8, 32⟩,
  ⟨156, 16, 8, 6, 32⟩,
  ⟨156, 20, 8, 8, 48⟩,
  ⟨156, 128, 8, 8, 32⟩,
  ⟨156, 132, 6, 8, 50⟩,
  ⟨156, 136, 6, 10, 48⟩,
  ⟨156, 144, 6, 8, 50⟩,
  ⟨156, 148, 6, 10, 54⟩,
  ⟨157, 1, 8, 4, 38⟩,
  ⟨157, 4, 8, 6, 38⟩,
  ⟨157, 5, 6, 6, 60⟩,
  ⟨157, 8, 6, 8, 38⟩,
  ⟨157, 9, 6, 8, 58⟩,
  ⟨157, 16, 6, 6, 40⟩,
  ⟨157, 17, 6, 6, 58⟩,
  ⟨157, 20, 6, 6, 60⟩,
  ⟨157, 21, 6, 8, 68⟩,
  ⟨157, 128, 6, 8, 38⟩,
  ⟨157, 129, 6, 8, 58⟩,
  ⟨157, 132, 6, 8, 58⟩,
  ⟨157, 133, 6, 8, 68⟩,
  ⟨157, 136, 6, 8, 58⟩,
  ⟨157, 137, 4, 8, 68⟩,
  ⟨157, 144, 6, 8, 58⟩,
  ⟨157, 145, 6, 8, 66⟩,
  ⟨157, 148, 6, 8, 68⟩,
  ⟨157, 149, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range152Keys : erdos1011PriceS9A5L7Range152Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range152Domain 152 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range152Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range152Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range152 {R J : Nat}
    (hR : 152 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range152Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range152Keys erdos1011PriceS9A5L7Range152Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range152
