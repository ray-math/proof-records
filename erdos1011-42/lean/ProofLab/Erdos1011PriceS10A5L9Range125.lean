import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range125Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 8, 4, 46⟩,
  ⟨125, 4, 8, 6, 46⟩,
  ⟨125, 5, 6, 6, 76⟩,
  ⟨125, 8, 6, 8, 48⟩,
  ⟨125, 9, 6, 8, 74⟩,
  ⟨125, 16, 6, 8, 48⟩,
  ⟨125, 17, 6, 8, 74⟩,
  ⟨125, 20, 6, 8, 74⟩,
  ⟨125, 21, 6, 8, 90⟩,
  ⟨125, 32, 6, 8, 48⟩,
  ⟨125, 33, 6, 8, 74⟩,
  ⟨125, 36, 6, 8, 74⟩,
  ⟨125, 37, 6, 8, 90⟩,
  ⟨125, 40, 6, 8, 74⟩,
  ⟨125, 41, 6, 8, 90⟩,
  ⟨125, 64, 8, 6, 48⟩,
  ⟨125, 65, 6, 6, 74⟩,
  ⟨125, 68, 6, 6, 76⟩,
  ⟨125, 69, 6, 8, 90⟩,
  ⟨125, 72, 6, 8, 74⟩,
  ⟨125, 73, 6, 8, 88⟩,
  ⟨125, 80, 6, 8, 74⟩,
  ⟨125, 81, 6, 8, 88⟩,
  ⟨125, 84, 6, 8, 90⟩,
  ⟨125, 85, 6, 8, 96⟩,
  ⟨126, 2, 6, 6, 44⟩,
  ⟨126, 4, 6, 6, 44⟩,
  ⟨126, 8, 6, 6, 44⟩,
  ⟨126, 10, 6, 8, 70⟩,
  ⟨126, 16, 6, 6, 44⟩,
  ⟨126, 18, 6, 8, 70⟩,
  ⟨126, 20, 6, 8, 70⟩,
  ⟨126, 32, 6, 6, 44⟩,
  ⟨126, 34, 6, 8, 70⟩,
  ⟨126, 36, 6, 8, 70⟩,
  ⟨126, 40, 6, 8, 70⟩,
  ⟨126, 42, 6, 8, 88⟩,
  ⟨126, 64, 6, 6, 44⟩,
  ⟨126, 66, 6, 6, 70⟩,
  ⟨126, 68, 6, 8, 70⟩,
  ⟨126, 72, 6, 8, 70⟩,
  ⟨126, 74, 6, 8, 86⟩,
  ⟨126, 80, 6, 8, 70⟩,
  ⟨126, 82, 6, 8, 86⟩,
  ⟨126, 84, 6, 8, 88⟩,
  ⟨127, 1, 6, 4, 42⟩,
  ⟨127, 2, 6, 6, 42⟩,
  ⟨127, 4, 6, 6, 42⟩,
  ⟨127, 5, 4, 6, 72⟩,
  ⟨127, 8, 6, 6, 42⟩,
  ⟨127, 9, 4, 6, 72⟩,
  ⟨127, 10, 4, 6, 72⟩,
  ⟨127, 16, 6, 6, 42⟩,
  ⟨127, 17, 4, 6, 72⟩,
  ⟨127, 18, 4, 6, 72⟩,
  ⟨127, 20, 4, 6, 72⟩,
  ⟨127, 21, 4, 8, 88⟩,
  ⟨127, 32, 6, 6, 42⟩,
  ⟨127, 33, 4, 6, 72⟩,
  ⟨127, 34, 4, 6, 72⟩,
  ⟨127, 36, 4, 6, 72⟩,
  ⟨127, 37, 4, 8, 88⟩,
  ⟨127, 40, 4, 6, 72⟩,
  ⟨127, 41, 4, 8, 88⟩,
  ⟨127, 42, 4, 8, 88⟩,
  ⟨127, 64, 6, 4, 42⟩,
  ⟨127, 65, 4, 6, 72⟩,
  ⟨127, 66, 4, 6, 72⟩,
  ⟨127, 68, 4, 6, 72⟩,
  ⟨127, 69, 4, 6, 88⟩,
  ⟨127, 72, 4, 6, 72⟩,
  ⟨127, 73, 4, 6, 88⟩,
  ⟨127, 74, 4, 8, 88⟩,
  ⟨127, 80, 4, 6, 72⟩,
  ⟨127, 81, 4, 6, 88⟩,
  ⟨127, 82, 4, 8, 88⟩,
  ⟨127, 84, 4, 8, 88⟩,
  ⟨127, 85, 4, 8, 98⟩,
  ⟨128, 128, 0, 10, 10⟩]

theorem erdos1011PriceS10A5L9Range125Keys : erdos1011PriceS10A5L9Range125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range125Domain 125 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range125Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 129) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range125Keys erdos1011PriceS10A5L9Range125Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range125
