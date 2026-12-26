import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range407Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range407Table : List Erdos1011PriceWitness := [
  ⟨407, 1, 6, 8, 48⟩,
  ⟨407, 2, 6, 8, 48⟩,
  ⟨407, 4, 8, 6, 46⟩,
  ⟨407, 5, 6, 8, 74⟩,
  ⟨407, 16, 8, 4, 46⟩,
  ⟨407, 17, 6, 8, 74⟩,
  ⟨407, 18, 6, 8, 74⟩,
  ⟨407, 20, 6, 6, 76⟩,
  ⟨407, 21, 6, 8, 90⟩,
  ⟨407, 128, 8, 6, 48⟩,
  ⟨407, 129, 6, 8, 74⟩,
  ⟨407, 130, 6, 8, 74⟩,
  ⟨407, 132, 6, 6, 76⟩,
  ⟨407, 133, 6, 8, 90⟩,
  ⟨407, 144, 6, 6, 74⟩,
  ⟨407, 145, 6, 8, 88⟩,
  ⟨407, 146, 6, 8, 88⟩,
  ⟨407, 148, 6, 8, 90⟩,
  ⟨407, 149, 6, 8, 96⟩,
  ⟨407, 256, 6, 8, 48⟩,
  ⟨407, 258, 6, 8, 74⟩,
  ⟨407, 260, 6, 8, 74⟩,
  ⟨407, 272, 6, 8, 74⟩,
  ⟨407, 274, 6, 8, 90⟩,
  ⟨407, 276, 6, 8, 90⟩,
  ⟨408, 8, 8, 8, 36⟩,
  ⟨408, 16, 8, 8, 36⟩,
  ⟨408, 128, 8, 8, 36⟩,
  ⟨408, 136, 8, 10, 54⟩,
  ⟨408, 144, 8, 10, 52⟩,
  ⟨408, 256, 8, 8, 36⟩,
  ⟨408, 264, 8, 8, 56⟩,
  ⟨408, 272, 8, 10, 54⟩,
  ⟨409, 1, 8, 8, 40⟩,
  ⟨409, 8, 8, 8, 40⟩,
  ⟨409, 9, 8, 8, 64⟩,
  ⟨409, 16, 8, 8, 40⟩,
  ⟨409, 17, 8, 8, 66⟩,
  ⟨409, 128, 8, 8, 40⟩,
  ⟨409, 129, 8, 8, 66⟩,
  ⟨409, 136, 8, 8, 66⟩,
  ⟨409, 137, 6, 8, 78⟩,
  ⟨409, 144, 8, 8, 64⟩,
  ⟨409, 145, 6, 8, 78⟩,
  ⟨409, 256, 8, 8, 40⟩,
  ⟨409, 264, 6, 8, 68⟩,
  ⟨409, 272, 6, 8, 68⟩,
  ⟨410, 2, 8, 6, 42⟩,
  ⟨410, 8, 8, 8, 44⟩,
  ⟨410, 10, 8, 8, 68⟩,
  ⟨410, 16, 8, 8, 44⟩,
  ⟨410, 18, 8, 8, 68⟩,
  ⟨410, 128, 8, 8, 44⟩,
  ⟨410, 130, 8, 8, 68⟩,
  ⟨410, 136, 8, 8, 70⟩,
  ⟨410, 138, 8, 8, 80⟩,
  ⟨410, 144, 6, 10, 64⟩,
  ⟨410, 146, 6, 8, 74⟩,
  ⟨410, 256, 8, 8, 44⟩,
  ⟨410, 258, 8, 8, 68⟩,
  ⟨410, 264, 8, 8, 68⟩,
  ⟨410, 266, 8, 8, 80⟩,
  ⟨410, 272, 8, 8, 70⟩,
  ⟨410, 274, 8, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range407Keys : erdos1011PriceS10A5L9Range407Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range407Domain 407 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range407Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range407Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range407 {R J : Nat}
    (hR : 407 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range407Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range407Keys erdos1011PriceS10A5L9Range407Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range407
