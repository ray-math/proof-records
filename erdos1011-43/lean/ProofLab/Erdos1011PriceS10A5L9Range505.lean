import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range505Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 6, 4, 42⟩,
  ⟨505, 8, 6, 4, 42⟩,
  ⟨505, 9, 4, 6, 72⟩,
  ⟨505, 16, 6, 6, 42⟩,
  ⟨505, 17, 4, 6, 72⟩,
  ⟨505, 32, 6, 6, 42⟩,
  ⟨505, 33, 4, 6, 72⟩,
  ⟨505, 40, 4, 6, 72⟩,
  ⟨505, 41, 4, 6, 88⟩,
  ⟨505, 64, 6, 6, 42⟩,
  ⟨505, 65, 4, 6, 72⟩,
  ⟨505, 72, 4, 6, 72⟩,
  ⟨505, 73, 4, 6, 88⟩,
  ⟨505, 80, 4, 6, 72⟩,
  ⟨505, 81, 4, 8, 88⟩,
  ⟨505, 128, 6, 6, 42⟩,
  ⟨505, 129, 4, 6, 72⟩,
  ⟨505, 136, 4, 6, 72⟩,
  ⟨505, 137, 4, 6, 88⟩,
  ⟨505, 144, 4, 6, 72⟩,
  ⟨505, 145, 4, 8, 88⟩,
  ⟨505, 160, 4, 6, 72⟩,
  ⟨505, 161, 4, 8, 88⟩,
  ⟨505, 168, 4, 8, 88⟩,
  ⟨505, 169, 4, 8, 98⟩,
  ⟨505, 256, 6, 6, 42⟩,
  ⟨505, 264, 4, 6, 72⟩,
  ⟨505, 272, 4, 6, 72⟩,
  ⟨505, 288, 4, 6, 72⟩,
  ⟨505, 296, 4, 8, 88⟩,
  ⟨505, 320, 4, 6, 72⟩,
  ⟨505, 328, 4, 8, 88⟩,
  ⟨505, 336, 4, 8, 88⟩,
  ⟨506, 2, 6, 2, 48⟩,
  ⟨506, 8, 6, 4, 50⟩,
  ⟨506, 10, 6, 4, 80⟩,
  ⟨506, 16, 6, 6, 50⟩,
  ⟨506, 18, 6, 6, 80⟩,
  ⟨506, 32, 6, 6, 50⟩,
  ⟨506, 34, 6, 6, 80⟩,
  ⟨506, 40, 6, 6, 82⟩,
  ⟨506, 42, 6, 6, 102⟩,
  ⟨506, 64, 6, 6, 50⟩,
  ⟨506, 66, 6, 6, 80⟩,
  ⟨506, 72, 6, 6, 82⟩,
  ⟨506, 74, 6, 6, 102⟩,
  ⟨506, 80, 5, 8, 82⟩,
  ⟨506, 82, 4, 8, 100⟩,
  ⟨506, 128, 6, 6, 50⟩,
  ⟨506, 130, 6, 6, 80⟩,
  ⟨506, 136, 6, 6, 82⟩,
  ⟨506, 138, 6, 6, 102⟩,
  ⟨506, 144, 4, 8, 82⟩,
  ⟨506, 146, 4, 8, 98⟩,
  ⟨506, 160, 5, 8, 82⟩,
  ⟨506, 162, 4, 8, 100⟩,
  ⟨506, 168, 4, 8, 100⟩,
  ⟨506, 170, 4, 8, 110⟩,
  ⟨506, 256, 6, 4, 50⟩,
  ⟨506, 258, 6, 4, 80⟩,
  ⟨506, 264, 6, 6, 80⟩,
  ⟨506, 266, 6, 6, 100⟩,
  ⟨506, 272, 6, 6, 82⟩,
  ⟨506, 274, 6, 6, 102⟩,
  ⟨506, 288, 6, 6, 82⟩,
  ⟨506, 290, 6, 6, 102⟩,
  ⟨506, 296, 5, 8, 102⟩,
  ⟨506, 298, 5, 8, 112⟩,
  ⟨506, 320, 6, 6, 82⟩,
  ⟨506, 322, 6, 6, 102⟩,
  ⟨506, 328, 5, 8, 102⟩,
  ⟨506, 330, 5, 8, 112⟩,
  ⟨506, 336, 4, 8, 100⟩,
  ⟨506, 338, 4, 8, 110⟩]

theorem erdos1011PriceS10A5L9Range505Keys : erdos1011PriceS10A5L9Range505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range505Domain 505 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range505Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range505Keys erdos1011PriceS10A5L9Range505Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range505
