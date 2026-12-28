import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range393Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range393Table : List Erdos1011PriceWitness := [
  ⟨393, 1, 8, 6, 30⟩,
  ⟨393, 8, 8, 6, 30⟩,
  ⟨393, 9, 6, 6, 44⟩,
  ⟨393, 128, 6, 8, 30⟩,
  ⟨393, 129, 6, 8, 44⟩,
  ⟨393, 136, 6, 8, 44⟩,
  ⟨393, 137, 6, 8, 46⟩,
  ⟨393, 256, 6, 8, 30⟩,
  ⟨393, 257, 6, 8, 44⟩,
  ⟨393, 264, 6, 8, 44⟩,
  ⟨393, 265, 6, 8, 46⟩,
  ⟨393, 384, 4, 8, 44⟩,
  ⟨393, 385, 4, 10, 46⟩,
  ⟨393, 392, 4, 10, 46⟩,
  ⟨393, 393, 0, 10, 40⟩,
  ⟨394, 2, 8, 4, 30⟩,
  ⟨394, 8, 8, 4, 30⟩,
  ⟨394, 10, 8, 6, 44⟩,
  ⟨394, 128, 6, 8, 32⟩,
  ⟨394, 130, 6, 8, 46⟩,
  ⟨394, 136, 6, 8, 46⟩,
  ⟨394, 138, 6, 8, 48⟩,
  ⟨394, 256, 6, 8, 32⟩,
  ⟨394, 258, 6, 8, 46⟩,
  ⟨394, 264, 6, 8, 46⟩,
  ⟨394, 266, 6, 8, 48⟩,
  ⟨394, 384, 4, 10, 40⟩,
  ⟨394, 386, 4, 10, 44⟩,
  ⟨394, 392, 4, 10, 44⟩,
  ⟨394, 394, 0, 10, 40⟩,
  ⟨395, 1, 6, 6, 34⟩,
  ⟨395, 2, 6, 4, 34⟩,
  ⟨395, 8, 6, 4, 32⟩,
  ⟨395, 9, 6, 6, 52⟩,
  ⟨395, 10, 6, 6, 52⟩,
  ⟨395, 128, 6, 6, 34⟩,
  ⟨395, 129, 4, 8, 54⟩,
  ⟨395, 130, 6, 6, 54⟩,
  ⟨395, 136, 6, 6, 52⟩,
  ⟨395, 137, 4, 8, 62⟩,
  ⟨395, 138, 6, 8, 62⟩,
  ⟨395, 256, 6, 6, 34⟩,
  ⟨395, 257, 4, 8, 54⟩,
  ⟨395, 258, 6, 6, 54⟩,
  ⟨395, 264, 6, 6, 52⟩,
  ⟨395, 265, 4, 8, 62⟩,
  ⟨395, 266, 6, 8, 62⟩,
  ⟨395, 384, 4, 8, 48⟩,
  ⟨395, 385, 3, 8, 56⟩,
  ⟨395, 386, 4, 8, 56⟩,
  ⟨395, 392, 4, 8, 56⟩,
  ⟨395, 393, 2, 8, 58⟩,
  ⟨395, 394, 4, 8, 60⟩,
  ⟨396, 4, 6, 6, 28⟩,
  ⟨396, 8, 6, 6, 28⟩,
  ⟨396, 128, 6, 6, 28⟩,
  ⟨396, 132, 6, 8, 42⟩,
  ⟨396, 136, 6, 8, 42⟩,
  ⟨396, 256, 6, 6, 28⟩,
  ⟨396, 260, 6, 8, 42⟩,
  ⟨396, 264, 6, 8, 42⟩,
  ⟨396, 384, 6, 8, 42⟩,
  ⟨396, 388, 4, 10, 48⟩,
  ⟨396, 392, 4, 10, 48⟩]

theorem erdos1011PriceS9A5L7Range393Keys : erdos1011PriceS9A5L7Range393Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range393Domain 393 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range393Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range393Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range393 {R J : Nat}
    (hR : 393 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range393Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range393Keys erdos1011PriceS9A5L7Range393Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range393
