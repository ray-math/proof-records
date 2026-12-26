import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range430Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 8, 6, 50⟩,
  ⟨430, 4, 6, 8, 48⟩,
  ⟨430, 8, 8, 6, 50⟩,
  ⟨430, 10, 6, 8, 80⟩,
  ⟨430, 32, 8, 4, 48⟩,
  ⟨430, 34, 6, 6, 80⟩,
  ⟨430, 36, 6, 8, 74⟩,
  ⟨430, 40, 6, 6, 82⟩,
  ⟨430, 42, 6, 8, 94⟩,
  ⟨430, 128, 8, 6, 50⟩,
  ⟨430, 130, 6, 8, 80⟩,
  ⟨430, 132, 6, 8, 74⟩,
  ⟨430, 136, 6, 8, 80⟩,
  ⟨430, 138, 6, 8, 92⟩,
  ⟨430, 160, 6, 6, 82⟩,
  ⟨430, 162, 6, 8, 94⟩,
  ⟨430, 164, 6, 8, 90⟩,
  ⟨430, 168, 6, 8, 96⟩,
  ⟨430, 170, 6, 8, 98⟩,
  ⟨430, 256, 8, 6, 50⟩,
  ⟨430, 258, 6, 8, 82⟩,
  ⟨430, 260, 6, 8, 74⟩,
  ⟨430, 264, 6, 8, 80⟩,
  ⟨430, 266, 6, 8, 96⟩,
  ⟨430, 288, 6, 6, 80⟩,
  ⟨430, 290, 6, 8, 96⟩,
  ⟨430, 292, 6, 8, 88⟩,
  ⟨430, 296, 6, 8, 94⟩,
  ⟨430, 298, 6, 8, 100⟩,
  ⟨431, 1, 6, 6, 50⟩,
  ⟨431, 2, 6, 6, 50⟩,
  ⟨431, 4, 6, 6, 50⟩,
  ⟨431, 5, 5, 8, 82⟩,
  ⟨431, 8, 6, 4, 50⟩,
  ⟨431, 9, 6, 6, 82⟩,
  ⟨431, 10, 6, 6, 82⟩,
  ⟨431, 32, 6, 2, 48⟩,
  ⟨431, 33, 6, 6, 80⟩,
  ⟨431, 34, 6, 6, 80⟩,
  ⟨431, 36, 6, 6, 80⟩,
  ⟨431, 37, 4, 8, 100⟩,
  ⟨431, 40, 6, 4, 80⟩,
  ⟨431, 41, 6, 6, 102⟩,
  ⟨431, 42, 6, 6, 102⟩,
  ⟨431, 128, 6, 4, 50⟩,
  ⟨431, 129, 6, 6, 82⟩,
  ⟨431, 130, 6, 6, 82⟩,
  ⟨431, 132, 6, 6, 82⟩,
  ⟨431, 133, 4, 8, 100⟩,
  ⟨431, 136, 6, 6, 80⟩,
  ⟨431, 137, 5, 8, 102⟩,
  ⟨431, 138, 5, 8, 102⟩,
  ⟨431, 160, 6, 4, 80⟩,
  ⟨431, 161, 6, 6, 102⟩,
  ⟨431, 162, 6, 6, 102⟩,
  ⟨431, 164, 6, 6, 102⟩,
  ⟨431, 165, 4, 8, 110⟩,
  ⟨431, 168, 6, 6, 100⟩,
  ⟨431, 169, 5, 8, 112⟩,
  ⟨431, 170, 5, 8, 112⟩,
  ⟨431, 256, 6, 6, 50⟩,
  ⟨431, 258, 5, 8, 82⟩,
  ⟨431, 260, 4, 8, 82⟩,
  ⟨431, 264, 6, 6, 82⟩,
  ⟨431, 266, 4, 8, 100⟩,
  ⟨431, 288, 6, 6, 80⟩,
  ⟨431, 290, 4, 8, 100⟩,
  ⟨431, 292, 4, 8, 98⟩,
  ⟨431, 296, 6, 6, 102⟩,
  ⟨431, 298, 4, 8, 110⟩,
  ⟨432, 16, 8, 8, 36⟩,
  ⟨432, 32, 8, 8, 36⟩,
  ⟨432, 128, 8, 8, 36⟩,
  ⟨432, 144, 8, 8, 54⟩,
  ⟨432, 160, 8, 10, 56⟩,
  ⟨432, 256, 8, 8, 36⟩,
  ⟨432, 272, 8, 10, 52⟩,
  ⟨432, 288, 8, 8, 54⟩]

theorem erdos1011PriceS10A5L9Range430Keys : erdos1011PriceS10A5L9Range430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range430Domain 430 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range430Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range430Keys erdos1011PriceS10A5L9Range430Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range430
