import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range411Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 6, 8, 46⟩,
  ⟨411, 2, 8, 6, 46⟩,
  ⟨411, 8, 8, 6, 46⟩,
  ⟨411, 9, 6, 8, 72⟩,
  ⟨411, 10, 6, 6, 76⟩,
  ⟨411, 16, 6, 6, 48⟩,
  ⟨411, 17, 6, 8, 72⟩,
  ⟨411, 18, 6, 6, 74⟩,
  ⟨411, 128, 6, 6, 48⟩,
  ⟨411, 129, 6, 8, 72⟩,
  ⟨411, 130, 6, 6, 74⟩,
  ⟨411, 136, 6, 6, 74⟩,
  ⟨411, 137, 6, 8, 88⟩,
  ⟨411, 138, 6, 8, 90⟩,
  ⟨411, 144, 6, 8, 72⟩,
  ⟨411, 145, 6, 8, 88⟩,
  ⟨411, 146, 6, 8, 86⟩,
  ⟨411, 256, 6, 8, 46⟩,
  ⟨411, 258, 6, 8, 72⟩,
  ⟨411, 264, 6, 8, 72⟩,
  ⟨411, 266, 6, 8, 90⟩,
  ⟨411, 272, 6, 8, 72⟩,
  ⟨411, 274, 6, 8, 88⟩,
  ⟨412, 4, 8, 8, 40⟩,
  ⟨412, 8, 8, 8, 40⟩,
  ⟨412, 16, 8, 8, 40⟩,
  ⟨412, 20, 8, 8, 66⟩,
  ⟨412, 128, 8, 8, 40⟩,
  ⟨412, 132, 8, 8, 66⟩,
  ⟨412, 136, 6, 8, 68⟩,
  ⟨412, 144, 8, 8, 64⟩,
  ⟨412, 148, 6, 8, 78⟩,
  ⟨412, 256, 8, 8, 40⟩,
  ⟨412, 260, 8, 8, 64⟩,
  ⟨412, 264, 6, 8, 68⟩,
  ⟨412, 272, 8, 8, 66⟩,
  ⟨412, 276, 6, 8, 78⟩,
  ⟨413, 1, 8, 6, 46⟩,
  ⟨413, 4, 8, 6, 46⟩,
  ⟨413, 5, 6, 6, 76⟩,
  ⟨413, 8, 6, 8, 46⟩,
  ⟨413, 9, 6, 8, 72⟩,
  ⟨413, 16, 6, 6, 48⟩,
  ⟨413, 17, 6, 6, 74⟩,
  ⟨413, 20, 6, 6, 74⟩,
  ⟨413, 21, 6, 8, 90⟩,
  ⟨413, 128, 6, 6, 48⟩,
  ⟨413, 129, 6, 6, 74⟩,
  ⟨413, 132, 6, 6, 74⟩,
  ⟨413, 133, 6, 8, 90⟩,
  ⟨413, 136, 6, 8, 72⟩,
  ⟨413, 137, 6, 8, 88⟩,
  ⟨413, 144, 6, 8, 72⟩,
  ⟨413, 145, 6, 8, 86⟩,
  ⟨413, 148, 6, 8, 86⟩,
  ⟨413, 149, 6, 8, 94⟩,
  ⟨413, 256, 6, 8, 46⟩,
  ⟨413, 260, 6, 8, 72⟩,
  ⟨413, 264, 6, 8, 72⟩,
  ⟨413, 272, 6, 8, 72⟩,
  ⟨413, 276, 6, 8, 88⟩]

theorem erdos1011PriceS10A5L9Range411Keys : erdos1011PriceS10A5L9Range411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range411Domain 411 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range411Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 414) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range411Keys erdos1011PriceS10A5L9Range411Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range411
