import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range461Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 8, 6, 46⟩,
  ⟨461, 4, 8, 6, 46⟩,
  ⟨461, 5, 6, 6, 76⟩,
  ⟨461, 8, 6, 6, 48⟩,
  ⟨461, 9, 6, 6, 74⟩,
  ⟨461, 64, 6, 6, 48⟩,
  ⟨461, 65, 6, 6, 74⟩,
  ⟨461, 68, 6, 6, 74⟩,
  ⟨461, 69, 6, 8, 90⟩,
  ⟨461, 72, 6, 8, 72⟩,
  ⟨461, 73, 6, 8, 86⟩,
  ⟨461, 128, 6, 8, 46⟩,
  ⟨461, 129, 6, 8, 72⟩,
  ⟨461, 132, 6, 8, 72⟩,
  ⟨461, 133, 6, 8, 90⟩,
  ⟨461, 136, 6, 8, 72⟩,
  ⟨461, 137, 6, 8, 88⟩,
  ⟨461, 256, 6, 8, 46⟩,
  ⟨461, 260, 6, 8, 72⟩,
  ⟨461, 264, 6, 8, 72⟩,
  ⟨461, 320, 6, 8, 72⟩,
  ⟨461, 324, 6, 8, 88⟩,
  ⟨461, 328, 6, 8, 88⟩,
  ⟨462, 2, 8, 6, 46⟩,
  ⟨462, 4, 6, 8, 46⟩,
  ⟨462, 8, 6, 6, 48⟩,
  ⟨462, 10, 6, 6, 74⟩,
  ⟨462, 64, 6, 6, 48⟩,
  ⟨462, 66, 6, 6, 74⟩,
  ⟨462, 68, 6, 8, 72⟩,
  ⟨462, 72, 6, 8, 72⟩,
  ⟨462, 74, 6, 8, 86⟩,
  ⟨462, 128, 6, 8, 46⟩,
  ⟨462, 130, 6, 8, 72⟩,
  ⟨462, 132, 6, 8, 72⟩,
  ⟨462, 136, 6, 8, 72⟩,
  ⟨462, 138, 6, 8, 88⟩,
  ⟨462, 256, 8, 6, 46⟩,
  ⟨462, 258, 6, 6, 76⟩,
  ⟨462, 260, 6, 8, 72⟩,
  ⟨462, 264, 6, 6, 74⟩,
  ⟨462, 266, 6, 8, 90⟩,
  ⟨462, 320, 6, 6, 74⟩,
  ⟨462, 322, 6, 8, 90⟩,
  ⟨462, 324, 6, 8, 88⟩,
  ⟨462, 328, 6, 8, 86⟩,
  ⟨462, 330, 6, 8, 94⟩,
  ⟨463, 1, 6, 6, 42⟩,
  ⟨463, 2, 6, 6, 42⟩,
  ⟨463, 4, 6, 6, 42⟩,
  ⟨463, 5, 4, 6, 72⟩,
  ⟨463, 8, 6, 4, 42⟩,
  ⟨463, 9, 4, 6, 72⟩,
  ⟨463, 10, 4, 6, 72⟩,
  ⟨463, 64, 6, 4, 42⟩,
  ⟨463, 65, 4, 6, 72⟩,
  ⟨463, 66, 4, 6, 72⟩,
  ⟨463, 68, 4, 6, 72⟩,
  ⟨463, 69, 4, 8, 88⟩,
  ⟨463, 72, 4, 6, 72⟩,
  ⟨463, 73, 4, 6, 88⟩,
  ⟨463, 74, 4, 6, 88⟩,
  ⟨463, 128, 6, 6, 42⟩,
  ⟨463, 129, 4, 6, 72⟩,
  ⟨463, 130, 4, 6, 72⟩,
  ⟨463, 132, 4, 6, 72⟩,
  ⟨463, 133, 4, 8, 88⟩,
  ⟨463, 136, 4, 6, 72⟩,
  ⟨463, 137, 4, 8, 88⟩,
  ⟨463, 138, 4, 8, 88⟩,
  ⟨463, 256, 6, 6, 42⟩,
  ⟨463, 258, 4, 6, 72⟩,
  ⟨463, 260, 4, 6, 72⟩,
  ⟨463, 264, 4, 6, 72⟩,
  ⟨463, 266, 4, 8, 88⟩,
  ⟨463, 320, 4, 6, 72⟩,
  ⟨463, 322, 4, 8, 88⟩,
  ⟨463, 324, 4, 8, 88⟩,
  ⟨463, 328, 4, 6, 88⟩,
  ⟨463, 330, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range461Keys : erdos1011PriceS10A5L9Range461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range461Domain 461 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range461Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 464) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range461Keys erdos1011PriceS10A5L9Range461Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range461
