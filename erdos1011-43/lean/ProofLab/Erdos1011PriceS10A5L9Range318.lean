import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range318Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range318Table : List Erdos1011PriceWitness := [
  ⟨318, 2, 8, 6, 46⟩,
  ⟨318, 4, 6, 8, 48⟩,
  ⟨318, 8, 6, 8, 48⟩,
  ⟨318, 10, 6, 8, 74⟩,
  ⟨318, 16, 6, 8, 48⟩,
  ⟨318, 18, 6, 8, 74⟩,
  ⟨318, 20, 6, 8, 74⟩,
  ⟨318, 32, 8, 6, 48⟩,
  ⟨318, 34, 6, 6, 76⟩,
  ⟨318, 36, 6, 8, 74⟩,
  ⟨318, 40, 6, 8, 74⟩,
  ⟨318, 42, 6, 8, 90⟩,
  ⟨318, 256, 8, 4, 46⟩,
  ⟨318, 258, 6, 6, 76⟩,
  ⟨318, 260, 6, 8, 74⟩,
  ⟨318, 264, 6, 8, 74⟩,
  ⟨318, 266, 6, 8, 90⟩,
  ⟨318, 272, 6, 8, 74⟩,
  ⟨318, 274, 6, 8, 90⟩,
  ⟨318, 276, 6, 8, 90⟩,
  ⟨318, 288, 6, 6, 74⟩,
  ⟨318, 290, 6, 8, 90⟩,
  ⟨318, 292, 6, 8, 88⟩,
  ⟨318, 296, 6, 8, 88⟩,
  ⟨318, 298, 6, 8, 96⟩,
  ⟨319, 1, 6, 6, 42⟩,
  ⟨319, 2, 6, 6, 42⟩,
  ⟨319, 4, 6, 6, 42⟩,
  ⟨319, 5, 4, 6, 72⟩,
  ⟨319, 8, 6, 6, 42⟩,
  ⟨319, 9, 4, 6, 72⟩,
  ⟨319, 10, 4, 6, 72⟩,
  ⟨319, 16, 6, 6, 42⟩,
  ⟨319, 17, 4, 6, 72⟩,
  ⟨319, 18, 4, 6, 72⟩,
  ⟨319, 20, 4, 6, 72⟩,
  ⟨319, 21, 4, 8, 88⟩,
  ⟨319, 32, 6, 4, 42⟩,
  ⟨319, 33, 4, 6, 72⟩,
  ⟨319, 34, 4, 6, 72⟩,
  ⟨319, 36, 4, 6, 72⟩,
  ⟨319, 37, 4, 8, 88⟩,
  ⟨319, 40, 4, 6, 72⟩,
  ⟨319, 41, 4, 8, 88⟩,
  ⟨319, 42, 4, 8, 88⟩,
  ⟨319, 256, 6, 4, 42⟩,
  ⟨319, 258, 4, 6, 72⟩,
  ⟨319, 260, 4, 6, 72⟩,
  ⟨319, 264, 4, 6, 72⟩,
  ⟨319, 266, 4, 8, 88⟩,
  ⟨319, 272, 4, 6, 72⟩,
  ⟨319, 274, 4, 8, 88⟩,
  ⟨319, 276, 4, 8, 88⟩,
  ⟨319, 288, 4, 6, 72⟩,
  ⟨319, 290, 4, 6, 88⟩,
  ⟨319, 292, 4, 6, 88⟩,
  ⟨319, 296, 4, 6, 88⟩,
  ⟨319, 298, 4, 8, 98⟩,
  ⟨320, 64, 8, 8, 20⟩,
  ⟨320, 256, 8, 8, 20⟩,
  ⟨320, 320, 0, 10, 20⟩,
  ⟨321, 1, 8, 10, 28⟩,
  ⟨321, 64, 10, 8, 28⟩,
  ⟨321, 65, 8, 10, 38⟩,
  ⟨321, 256, 10, 8, 30⟩,
  ⟨321, 320, 10, 10, 40⟩,
  ⟨322, 2, 8, 8, 28⟩,
  ⟨322, 64, 8, 8, 28⟩,
  ⟨322, 66, 8, 8, 36⟩,
  ⟨322, 256, 8, 8, 28⟩,
  ⟨322, 258, 8, 8, 38⟩,
  ⟨322, 320, 8, 8, 38⟩,
  ⟨322, 322, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range318Keys : erdos1011PriceS10A5L9Range318Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range318Domain 318 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range318Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range318Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range318 {R J : Nat}
    (hR : 318 ≤ R ∧ R < 323) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range318Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range318Keys erdos1011PriceS10A5L9Range318Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range318
