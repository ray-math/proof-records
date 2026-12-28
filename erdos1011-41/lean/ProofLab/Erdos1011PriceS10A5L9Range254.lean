import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range254Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 6, 4, 42⟩,
  ⟨254, 4, 6, 6, 42⟩,
  ⟨254, 8, 6, 6, 42⟩,
  ⟨254, 10, 4, 6, 72⟩,
  ⟨254, 16, 6, 6, 42⟩,
  ⟨254, 18, 4, 6, 72⟩,
  ⟨254, 20, 4, 6, 72⟩,
  ⟨254, 32, 6, 6, 42⟩,
  ⟨254, 34, 4, 6, 72⟩,
  ⟨254, 36, 4, 6, 72⟩,
  ⟨254, 40, 4, 6, 72⟩,
  ⟨254, 42, 4, 8, 88⟩,
  ⟨254, 64, 6, 6, 42⟩,
  ⟨254, 66, 4, 6, 72⟩,
  ⟨254, 68, 4, 6, 72⟩,
  ⟨254, 72, 4, 6, 72⟩,
  ⟨254, 74, 4, 8, 88⟩,
  ⟨254, 80, 4, 6, 72⟩,
  ⟨254, 82, 4, 8, 88⟩,
  ⟨254, 84, 4, 8, 88⟩,
  ⟨254, 128, 6, 4, 42⟩,
  ⟨254, 130, 4, 6, 72⟩,
  ⟨254, 132, 4, 6, 72⟩,
  ⟨254, 136, 4, 6, 72⟩,
  ⟨254, 138, 4, 6, 88⟩,
  ⟨254, 144, 4, 6, 72⟩,
  ⟨254, 146, 4, 6, 88⟩,
  ⟨254, 148, 4, 8, 88⟩,
  ⟨254, 160, 4, 6, 72⟩,
  ⟨254, 162, 4, 6, 88⟩,
  ⟨254, 164, 4, 8, 88⟩,
  ⟨254, 168, 4, 8, 88⟩,
  ⟨254, 170, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range254Keys : erdos1011PriceS10A5L9Range254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range254Domain 254 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range254Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range254Keys erdos1011PriceS10A5L9Range254Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range254
