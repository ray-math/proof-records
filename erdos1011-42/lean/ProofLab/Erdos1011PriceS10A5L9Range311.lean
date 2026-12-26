import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range311Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range311Table : List Erdos1011PriceWitness := [
  ⟨311, 1, 6, 8, 46⟩,
  ⟨311, 2, 6, 8, 46⟩,
  ⟨311, 4, 8, 6, 46⟩,
  ⟨311, 5, 6, 8, 72⟩,
  ⟨311, 16, 8, 6, 46⟩,
  ⟨311, 17, 6, 8, 72⟩,
  ⟨311, 18, 6, 8, 72⟩,
  ⟨311, 20, 6, 6, 76⟩,
  ⟨311, 21, 6, 8, 90⟩,
  ⟨311, 32, 6, 6, 48⟩,
  ⟨311, 33, 6, 8, 72⟩,
  ⟨311, 34, 6, 8, 72⟩,
  ⟨311, 36, 6, 6, 74⟩,
  ⟨311, 37, 6, 8, 88⟩,
  ⟨311, 256, 6, 6, 48⟩,
  ⟨311, 258, 6, 8, 72⟩,
  ⟨311, 260, 6, 6, 74⟩,
  ⟨311, 272, 6, 6, 74⟩,
  ⟨311, 274, 6, 8, 88⟩,
  ⟨311, 276, 6, 8, 90⟩,
  ⟨311, 288, 6, 8, 72⟩,
  ⟨311, 290, 6, 8, 88⟩,
  ⟨311, 292, 6, 8, 86⟩,
  ⟨312, 8, 8, 8, 38⟩,
  ⟨312, 16, 8, 10, 36⟩,
  ⟨312, 32, 8, 8, 38⟩,
  ⟨312, 40, 8, 10, 56⟩,
  ⟨312, 256, 8, 8, 38⟩,
  ⟨312, 264, 8, 8, 56⟩,
  ⟨312, 272, 8, 10, 54⟩,
  ⟨312, 288, 8, 8, 54⟩,
  ⟨312, 296, 8, 10, 58⟩,
  ⟨313, 1, 8, 8, 40⟩,
  ⟨313, 8, 8, 8, 40⟩,
  ⟨313, 9, 8, 8, 64⟩,
  ⟨313, 16, 8, 8, 40⟩,
  ⟨313, 17, 6, 8, 68⟩,
  ⟨313, 32, 8, 8, 40⟩,
  ⟨313, 33, 8, 8, 66⟩,
  ⟨313, 40, 8, 8, 66⟩,
  ⟨313, 41, 6, 8, 78⟩,
  ⟨313, 256, 8, 8, 40⟩,
  ⟨313, 264, 8, 8, 66⟩,
  ⟨313, 272, 6, 8, 68⟩,
  ⟨313, 288, 8, 8, 64⟩,
  ⟨313, 296, 6, 8, 78⟩,
  ⟨314, 2, 8, 6, 44⟩,
  ⟨314, 8, 8, 8, 46⟩,
  ⟨314, 10, 8, 8, 70⟩,
  ⟨314, 16, 8, 10, 44⟩,
  ⟨314, 18, 8, 8, 70⟩,
  ⟨314, 32, 8, 8, 46⟩,
  ⟨314, 34, 8, 8, 70⟩,
  ⟨314, 40, 8, 8, 72⟩,
  ⟨314, 42, 8, 8, 82⟩,
  ⟨314, 256, 8, 6, 46⟩,
  ⟨314, 258, 8, 6, 70⟩,
  ⟨314, 264, 8, 8, 70⟩,
  ⟨314, 266, 8, 8, 80⟩,
  ⟨314, 272, 8, 10, 70⟩,
  ⟨314, 274, 8, 10, 80⟩,
  ⟨314, 288, 8, 8, 70⟩,
  ⟨314, 290, 8, 8, 78⟩,
  ⟨314, 296, 8, 8, 80⟩,
  ⟨314, 298, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L9Range311Keys : erdos1011PriceS10A5L9Range311Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range311Domain 311 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range311Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range311Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range311 {R J : Nat}
    (hR : 311 ≤ R ∧ R < 315) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range311Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range311Keys erdos1011PriceS10A5L9Range311Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range311
