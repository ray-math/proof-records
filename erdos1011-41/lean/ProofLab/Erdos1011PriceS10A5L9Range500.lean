import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range500Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 8, 4, 46⟩,
  ⟨500, 16, 8, 6, 46⟩,
  ⟨500, 20, 6, 6, 76⟩,
  ⟨500, 32, 6, 8, 48⟩,
  ⟨500, 36, 6, 8, 74⟩,
  ⟨500, 64, 6, 8, 48⟩,
  ⟨500, 68, 6, 8, 74⟩,
  ⟨500, 80, 6, 8, 74⟩,
  ⟨500, 84, 6, 8, 90⟩,
  ⟨500, 128, 6, 8, 48⟩,
  ⟨500, 132, 6, 8, 74⟩,
  ⟨500, 144, 6, 8, 74⟩,
  ⟨500, 148, 6, 8, 90⟩,
  ⟨500, 160, 6, 8, 74⟩,
  ⟨500, 164, 6, 8, 90⟩,
  ⟨500, 256, 8, 6, 48⟩,
  ⟨500, 260, 6, 6, 74⟩,
  ⟨500, 272, 6, 6, 76⟩,
  ⟨500, 276, 6, 8, 90⟩,
  ⟨500, 288, 6, 8, 74⟩,
  ⟨500, 292, 6, 8, 88⟩,
  ⟨500, 320, 6, 8, 74⟩,
  ⟨500, 324, 6, 8, 88⟩,
  ⟨500, 336, 6, 8, 90⟩,
  ⟨500, 340, 6, 8, 96⟩,
  ⟨501, 1, 6, 4, 50⟩,
  ⟨501, 4, 6, 2, 48⟩,
  ⟨501, 5, 6, 4, 80⟩,
  ⟨501, 16, 6, 4, 50⟩,
  ⟨501, 17, 6, 6, 80⟩,
  ⟨501, 20, 6, 4, 80⟩,
  ⟨501, 21, 6, 6, 100⟩,
  ⟨501, 32, 6, 6, 50⟩,
  ⟨501, 33, 6, 6, 82⟩,
  ⟨501, 36, 6, 6, 80⟩,
  ⟨501, 37, 6, 6, 102⟩,
  ⟨501, 64, 6, 6, 50⟩,
  ⟨501, 65, 6, 6, 82⟩,
  ⟨501, 68, 6, 6, 80⟩,
  ⟨501, 69, 6, 6, 102⟩,
  ⟨501, 80, 6, 6, 82⟩,
  ⟨501, 81, 5, 8, 102⟩,
  ⟨501, 84, 6, 6, 102⟩,
  ⟨501, 85, 5, 8, 112⟩,
  ⟨501, 128, 6, 6, 50⟩,
  ⟨501, 129, 6, 6, 82⟩,
  ⟨501, 132, 6, 6, 80⟩,
  ⟨501, 133, 6, 6, 102⟩,
  ⟨501, 144, 6, 6, 82⟩,
  ⟨501, 145, 5, 8, 102⟩,
  ⟨501, 148, 6, 6, 102⟩,
  ⟨501, 149, 5, 8, 112⟩,
  ⟨501, 160, 5, 8, 82⟩,
  ⟨501, 161, 4, 8, 100⟩,
  ⟨501, 164, 4, 8, 100⟩,
  ⟨501, 165, 4, 8, 110⟩,
  ⟨501, 256, 6, 6, 50⟩,
  ⟨501, 260, 6, 6, 80⟩,
  ⟨501, 272, 6, 6, 82⟩,
  ⟨501, 276, 6, 6, 102⟩,
  ⟨501, 288, 4, 8, 82⟩,
  ⟨501, 292, 4, 8, 98⟩,
  ⟨501, 320, 5, 8, 82⟩,
  ⟨501, 324, 4, 8, 100⟩,
  ⟨501, 336, 4, 8, 100⟩,
  ⟨501, 340, 4, 8, 110⟩]

theorem erdos1011PriceS10A5L9Range500Keys : erdos1011PriceS10A5L9Range500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range500Domain 500 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range500Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range500Keys erdos1011PriceS10A5L9Range500Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range500
