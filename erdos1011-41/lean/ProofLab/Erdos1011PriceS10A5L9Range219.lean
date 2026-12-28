import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range219Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range219Table : List Erdos1011PriceWitness := [
  ⟨219, 1, 6, 6, 48⟩,
  ⟨219, 2, 6, 6, 48⟩,
  ⟨219, 8, 6, 6, 48⟩,
  ⟨219, 9, 6, 8, 72⟩,
  ⟨219, 10, 6, 8, 74⟩,
  ⟨219, 16, 6, 6, 48⟩,
  ⟨219, 17, 6, 8, 72⟩,
  ⟨219, 18, 6, 8, 72⟩,
  ⟨219, 64, 6, 6, 48⟩,
  ⟨219, 65, 6, 8, 72⟩,
  ⟨219, 66, 6, 8, 72⟩,
  ⟨219, 72, 6, 8, 72⟩,
  ⟨219, 73, 6, 8, 84⟩,
  ⟨219, 74, 6, 8, 88⟩,
  ⟨219, 80, 6, 8, 74⟩,
  ⟨219, 81, 6, 8, 88⟩,
  ⟨219, 82, 6, 8, 88⟩,
  ⟨219, 128, 6, 6, 48⟩,
  ⟨219, 129, 6, 8, 74⟩,
  ⟨219, 130, 6, 8, 72⟩,
  ⟨219, 136, 6, 8, 72⟩,
  ⟨219, 137, 6, 8, 88⟩,
  ⟨219, 138, 6, 8, 88⟩,
  ⟨219, 144, 6, 8, 72⟩,
  ⟨219, 145, 6, 8, 88⟩,
  ⟨219, 146, 6, 8, 84⟩,
  ⟨220, 4, 8, 8, 42⟩,
  ⟨220, 8, 8, 8, 42⟩,
  ⟨220, 16, 8, 6, 42⟩,
  ⟨220, 20, 8, 8, 66⟩,
  ⟨220, 64, 8, 6, 42⟩,
  ⟨220, 68, 8, 8, 66⟩,
  ⟨220, 72, 6, 8, 66⟩,
  ⟨220, 80, 8, 8, 68⟩,
  ⟨220, 84, 8, 8, 80⟩,
  ⟨220, 128, 8, 8, 42⟩,
  ⟨220, 132, 8, 8, 68⟩,
  ⟨220, 136, 6, 10, 64⟩,
  ⟨220, 144, 8, 8, 66⟩,
  ⟨220, 148, 8, 8, 78⟩,
  ⟨221, 1, 8, 4, 48⟩,
  ⟨221, 4, 8, 6, 50⟩,
  ⟨221, 5, 6, 6, 82⟩,
  ⟨221, 8, 6, 8, 48⟩,
  ⟨221, 9, 6, 8, 74⟩,
  ⟨221, 16, 8, 6, 50⟩,
  ⟨221, 17, 6, 6, 80⟩,
  ⟨221, 20, 6, 8, 80⟩,
  ⟨221, 21, 6, 8, 94⟩,
  ⟨221, 64, 8, 6, 50⟩,
  ⟨221, 65, 6, 6, 80⟩,
  ⟨221, 68, 6, 8, 80⟩,
  ⟨221, 69, 6, 8, 94⟩,
  ⟨221, 72, 6, 8, 74⟩,
  ⟨221, 73, 6, 8, 88⟩,
  ⟨221, 80, 6, 8, 82⟩,
  ⟨221, 81, 6, 8, 96⟩,
  ⟨221, 84, 6, 8, 96⟩,
  ⟨221, 85, 6, 8, 100⟩,
  ⟨221, 128, 8, 6, 50⟩,
  ⟨221, 129, 6, 6, 82⟩,
  ⟨221, 132, 6, 8, 80⟩,
  ⟨221, 133, 6, 8, 96⟩,
  ⟨221, 136, 6, 8, 74⟩,
  ⟨221, 137, 6, 8, 90⟩,
  ⟨221, 144, 6, 8, 80⟩,
  ⟨221, 145, 6, 8, 94⟩,
  ⟨221, 148, 6, 8, 92⟩,
  ⟨221, 149, 6, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range219Keys : erdos1011PriceS10A5L9Range219Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range219Domain 219 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range219Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range219Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range219 {R J : Nat}
    (hR : 219 ≤ R ∧ R < 222) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range219Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range219Keys erdos1011PriceS10A5L9Range219Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range219
