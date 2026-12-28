import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range109Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 8, 6, 42⟩,
  ⟨109, 4, 8, 8, 42⟩,
  ⟨109, 5, 8, 8, 68⟩,
  ⟨109, 8, 8, 8, 42⟩,
  ⟨109, 9, 8, 8, 66⟩,
  ⟨109, 32, 8, 8, 42⟩,
  ⟨109, 33, 8, 8, 66⟩,
  ⟨109, 36, 8, 8, 66⟩,
  ⟨109, 37, 8, 8, 78⟩,
  ⟨109, 40, 8, 8, 70⟩,
  ⟨109, 41, 8, 8, 80⟩,
  ⟨109, 64, 8, 8, 42⟩,
  ⟨109, 65, 6, 8, 66⟩,
  ⟨109, 68, 6, 8, 66⟩,
  ⟨109, 69, 6, 10, 74⟩,
  ⟨109, 72, 6, 8, 66⟩,
  ⟨109, 73, 6, 8, 72⟩,
  ⟨110, 2, 8, 8, 42⟩,
  ⟨110, 4, 8, 8, 42⟩,
  ⟨110, 8, 8, 6, 42⟩,
  ⟨110, 10, 8, 8, 66⟩,
  ⟨110, 32, 8, 6, 42⟩,
  ⟨110, 34, 8, 8, 66⟩,
  ⟨110, 36, 6, 8, 66⟩,
  ⟨110, 40, 8, 8, 68⟩,
  ⟨110, 42, 8, 8, 80⟩,
  ⟨110, 64, 8, 8, 42⟩,
  ⟨110, 66, 8, 8, 68⟩,
  ⟨110, 68, 6, 10, 64⟩,
  ⟨110, 72, 8, 8, 66⟩,
  ⟨110, 74, 8, 8, 78⟩,
  ⟨111, 1, 6, 6, 48⟩,
  ⟨111, 2, 6, 8, 46⟩,
  ⟨111, 4, 6, 8, 46⟩,
  ⟨111, 5, 6, 8, 72⟩,
  ⟨111, 8, 8, 6, 46⟩,
  ⟨111, 9, 6, 6, 74⟩,
  ⟨111, 10, 6, 8, 72⟩,
  ⟨111, 32, 8, 6, 46⟩,
  ⟨111, 33, 6, 6, 74⟩,
  ⟨111, 34, 6, 8, 72⟩,
  ⟨111, 36, 6, 8, 72⟩,
  ⟨111, 37, 6, 8, 88⟩,
  ⟨111, 40, 6, 6, 76⟩,
  ⟨111, 41, 6, 8, 90⟩,
  ⟨111, 42, 6, 8, 90⟩,
  ⟨111, 64, 6, 6, 48⟩,
  ⟨111, 65, 6, 8, 72⟩,
  ⟨111, 66, 6, 8, 72⟩,
  ⟨111, 68, 6, 8, 72⟩,
  ⟨111, 69, 6, 8, 88⟩,
  ⟨111, 72, 6, 6, 74⟩,
  ⟨111, 73, 6, 8, 86⟩,
  ⟨111, 74, 6, 8, 88⟩,
  ⟨112, 16, 10, 8, 30⟩,
  ⟨112, 32, 8, 10, 30⟩,
  ⟨112, 64, 10, 8, 30⟩,
  ⟨112, 80, 10, 10, 40⟩,
  ⟨113, 1, 8, 8, 38⟩,
  ⟨113, 16, 8, 8, 38⟩,
  ⟨113, 17, 8, 8, 56⟩,
  ⟨113, 32, 8, 10, 36⟩,
  ⟨113, 33, 8, 10, 54⟩,
  ⟨113, 64, 8, 8, 38⟩,
  ⟨113, 65, 8, 8, 54⟩,
  ⟨113, 80, 8, 10, 56⟩,
  ⟨113, 81, 8, 10, 58⟩,
  ⟨114, 2, 8, 8, 38⟩,
  ⟨114, 16, 8, 8, 38⟩,
  ⟨114, 18, 8, 8, 54⟩,
  ⟨114, 32, 8, 10, 36⟩,
  ⟨114, 34, 8, 10, 54⟩,
  ⟨114, 64, 8, 8, 38⟩,
  ⟨114, 66, 8, 8, 56⟩,
  ⟨114, 80, 8, 10, 56⟩,
  ⟨114, 82, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range109Keys : erdos1011PriceS10A5L9Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range109Domain 109 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range109Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range109Keys erdos1011PriceS10A5L9Range109Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range109
