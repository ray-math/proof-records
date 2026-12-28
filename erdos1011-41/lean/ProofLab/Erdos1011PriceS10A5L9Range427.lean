import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range427Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 8, 8, 52⟩,
  ⟨427, 2, 8, 6, 52⟩,
  ⟨427, 8, 8, 4, 50⟩,
  ⟨427, 9, 6, 8, 82⟩,
  ⟨427, 10, 8, 6, 84⟩,
  ⟨427, 32, 8, 4, 50⟩,
  ⟨427, 33, 6, 8, 82⟩,
  ⟨427, 34, 8, 6, 82⟩,
  ⟨427, 40, 8, 6, 80⟩,
  ⟨427, 41, 6, 8, 96⟩,
  ⟨427, 42, 8, 6, 100⟩,
  ⟨427, 128, 8, 6, 52⟩,
  ⟨427, 129, 6, 8, 82⟩,
  ⟨427, 130, 8, 8, 84⟩,
  ⟨427, 136, 8, 6, 82⟩,
  ⟨427, 137, 6, 8, 96⟩,
  ⟨427, 138, 8, 8, 100⟩,
  ⟨427, 160, 8, 6, 84⟩,
  ⟨427, 161, 6, 8, 98⟩,
  ⟨427, 162, 8, 8, 100⟩,
  ⟨427, 168, 8, 6, 100⟩,
  ⟨427, 169, 6, 8, 102⟩,
  ⟨427, 170, 8, 8, 102⟩,
  ⟨427, 256, 8, 8, 52⟩,
  ⟨427, 258, 6, 8, 82⟩,
  ⟨427, 264, 6, 8, 82⟩,
  ⟨427, 266, 6, 8, 98⟩,
  ⟨427, 288, 6, 8, 82⟩,
  ⟨427, 290, 6, 8, 96⟩,
  ⟨427, 296, 6, 8, 96⟩,
  ⟨427, 298, 6, 8, 102⟩,
  ⟨428, 4, 8, 8, 44⟩,
  ⟨428, 8, 8, 8, 44⟩,
  ⟨428, 32, 8, 6, 42⟩,
  ⟨428, 36, 8, 8, 68⟩,
  ⟨428, 40, 8, 8, 68⟩,
  ⟨428, 128, 8, 8, 44⟩,
  ⟨428, 132, 8, 8, 70⟩,
  ⟨428, 136, 8, 8, 68⟩,
  ⟨428, 160, 8, 8, 68⟩,
  ⟨428, 164, 8, 8, 80⟩,
  ⟨428, 168, 8, 8, 80⟩,
  ⟨428, 256, 8, 8, 44⟩,
  ⟨428, 260, 6, 10, 64⟩,
  ⟨428, 264, 8, 8, 70⟩,
  ⟨428, 288, 8, 8, 68⟩,
  ⟨428, 292, 6, 8, 74⟩,
  ⟨428, 296, 8, 8, 80⟩,
  ⟨429, 1, 8, 6, 50⟩,
  ⟨429, 4, 8, 6, 50⟩,
  ⟨429, 5, 6, 8, 82⟩,
  ⟨429, 8, 8, 6, 50⟩,
  ⟨429, 9, 6, 8, 80⟩,
  ⟨429, 32, 8, 4, 48⟩,
  ⟨429, 33, 6, 6, 80⟩,
  ⟨429, 36, 6, 6, 80⟩,
  ⟨429, 37, 6, 8, 96⟩,
  ⟨429, 40, 6, 6, 82⟩,
  ⟨429, 41, 6, 8, 94⟩,
  ⟨429, 128, 8, 6, 50⟩,
  ⟨429, 129, 6, 8, 80⟩,
  ⟨429, 132, 6, 8, 80⟩,
  ⟨429, 133, 6, 8, 96⟩,
  ⟨429, 136, 6, 8, 80⟩,
  ⟨429, 137, 6, 8, 92⟩,
  ⟨429, 160, 6, 6, 82⟩,
  ⟨429, 161, 6, 8, 94⟩,
  ⟨429, 164, 6, 8, 94⟩,
  ⟨429, 165, 6, 8, 100⟩,
  ⟨429, 168, 6, 8, 96⟩,
  ⟨429, 169, 6, 8, 98⟩,
  ⟨429, 256, 6, 8, 48⟩,
  ⟨429, 260, 6, 8, 74⟩,
  ⟨429, 264, 6, 8, 74⟩,
  ⟨429, 288, 6, 8, 74⟩,
  ⟨429, 292, 6, 8, 88⟩,
  ⟨429, 296, 6, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range427Keys : erdos1011PriceS10A5L9Range427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range427Domain 427 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range427Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range427Keys erdos1011PriceS10A5L9Range427Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range427
