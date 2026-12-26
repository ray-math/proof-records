import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range129Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range129Table : List Erdos1011PriceWitness := [
  ⟨129, 1, 8, 8, 20⟩,
  ⟨129, 128, 8, 8, 20⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 10, 20⟩,
  ⟨130, 128, 10, 10, 20⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 10, 8, 30⟩,
  ⟨131, 2, 8, 10, 28⟩,
  ⟨131, 128, 10, 8, 28⟩,
  ⟨131, 129, 10, 10, 40⟩,
  ⟨131, 130, 8, 10, 38⟩,
  ⟨132, 4, 10, 10, 20⟩,
  ⟨132, 128, 10, 10, 20⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 8, 8, 28⟩,
  ⟨133, 4, 8, 8, 28⟩,
  ⟨133, 5, 8, 8, 38⟩,
  ⟨133, 128, 8, 8, 28⟩,
  ⟨133, 129, 8, 8, 38⟩,
  ⟨133, 132, 8, 8, 36⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 10, 10, 30⟩,
  ⟨134, 4, 10, 10, 30⟩,
  ⟨134, 128, 10, 8, 30⟩,
  ⟨134, 130, 8, 10, 40⟩,
  ⟨134, 132, 10, 10, 40⟩,
  ⟨135, 1, 10, 8, 38⟩,
  ⟨135, 2, 8, 10, 36⟩,
  ⟨135, 4, 8, 8, 40⟩,
  ⟨135, 5, 8, 8, 58⟩,
  ⟨135, 128, 10, 6, 38⟩,
  ⟨135, 129, 8, 8, 58⟩,
  ⟨135, 130, 8, 10, 54⟩,
  ⟨135, 132, 8, 8, 56⟩,
  ⟨135, 133, 8, 10, 60⟩,
  ⟨136, 8, 10, 10, 20⟩,
  ⟨136, 128, 10, 10, 20⟩,
  ⟨136, 136, 0, 10, 20⟩,
  ⟨137, 1, 8, 8, 30⟩,
  ⟨137, 8, 8, 10, 28⟩,
  ⟨137, 9, 8, 10, 36⟩,
  ⟨137, 128, 10, 8, 28⟩,
  ⟨137, 129, 8, 10, 40⟩,
  ⟨137, 136, 8, 10, 38⟩,
  ⟨137, 137, 0, 10, 30⟩,
  ⟨138, 2, 8, 8, 30⟩,
  ⟨138, 8, 10, 8, 28⟩,
  ⟨138, 10, 8, 10, 40⟩,
  ⟨138, 128, 8, 10, 28⟩,
  ⟨138, 130, 8, 10, 36⟩,
  ⟨138, 136, 8, 10, 38⟩,
  ⟨138, 138, 0, 10, 30⟩,
  ⟨139, 1, 8, 8, 36⟩,
  ⟨139, 2, 8, 8, 36⟩,
  ⟨139, 8, 8, 8, 36⟩,
  ⟨139, 9, 8, 8, 52⟩,
  ⟨139, 10, 8, 10, 54⟩,
  ⟨139, 128, 8, 8, 36⟩,
  ⟨139, 129, 8, 10, 54⟩,
  ⟨139, 130, 8, 8, 52⟩,
  ⟨139, 136, 8, 8, 52⟩,
  ⟨139, 137, 8, 10, 56⟩,
  ⟨139, 138, 8, 10, 56⟩,
  ⟨140, 4, 8, 10, 30⟩,
  ⟨140, 8, 8, 10, 30⟩,
  ⟨140, 128, 10, 8, 28⟩,
  ⟨140, 132, 8, 10, 40⟩,
  ⟨140, 136, 8, 10, 40⟩,
  ⟨141, 1, 8, 6, 38⟩,
  ⟨141, 4, 8, 8, 38⟩,
  ⟨141, 5, 8, 8, 56⟩,
  ⟨141, 8, 8, 10, 36⟩,
  ⟨141, 9, 8, 8, 54⟩,
  ⟨141, 128, 8, 8, 38⟩,
  ⟨141, 129, 8, 8, 54⟩,
  ⟨141, 132, 8, 8, 54⟩,
  ⟨141, 133, 8, 10, 58⟩,
  ⟨141, 136, 8, 10, 54⟩,
  ⟨141, 137, 8, 10, 56⟩]

theorem erdos1011PriceS10A5L9Range129Keys : erdos1011PriceS10A5L9Range129Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range129Domain 129 13 := by decide +kernel

theorem erdos1011PriceS10A5L9Range129Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range129Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range129 {R J : Nat}
    (hR : 129 ≤ R ∧ R < 142) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range129Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range129Keys erdos1011PriceS10A5L9Range129Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range129
