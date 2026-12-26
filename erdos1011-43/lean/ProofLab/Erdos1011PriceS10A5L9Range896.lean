import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range896Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 8, 8, 26⟩,
  ⟨896, 256, 8, 8, 26⟩,
  ⟨896, 512, 8, 8, 26⟩,
  ⟨896, 640, 8, 10, 36⟩,
  ⟨896, 768, 8, 10, 36⟩,
  ⟨897, 1, 8, 6, 32⟩,
  ⟨897, 128, 8, 6, 32⟩,
  ⟨897, 129, 8, 8, 48⟩,
  ⟨897, 256, 8, 8, 32⟩,
  ⟨897, 512, 8, 8, 32⟩,
  ⟨897, 513, 8, 8, 50⟩,
  ⟨897, 640, 8, 8, 50⟩,
  ⟨897, 641, 8, 10, 54⟩,
  ⟨897, 768, 6, 10, 48⟩,
  ⟨898, 2, 8, 6, 32⟩,
  ⟨898, 128, 8, 8, 34⟩,
  ⟨898, 130, 8, 8, 50⟩,
  ⟨898, 256, 8, 6, 34⟩,
  ⟨898, 258, 8, 8, 50⟩,
  ⟨898, 512, 8, 8, 34⟩,
  ⟨898, 514, 6, 8, 50⟩,
  ⟨898, 640, 6, 10, 46⟩,
  ⟨898, 642, 6, 10, 50⟩,
  ⟨898, 768, 6, 8, 50⟩,
  ⟨898, 770, 6, 10, 54⟩,
  ⟨899, 1, 6, 6, 36⟩,
  ⟨899, 2, 6, 6, 36⟩,
  ⟨899, 128, 6, 6, 36⟩,
  ⟨899, 129, 6, 8, 56⟩,
  ⟨899, 130, 6, 6, 56⟩,
  ⟨899, 256, 6, 6, 36⟩,
  ⟨899, 258, 6, 8, 56⟩,
  ⟨899, 512, 6, 6, 36⟩,
  ⟨899, 513, 6, 8, 56⟩,
  ⟨899, 514, 6, 8, 56⟩,
  ⟨899, 640, 6, 8, 56⟩,
  ⟨899, 641, 6, 10, 68⟩,
  ⟨899, 642, 6, 8, 66⟩,
  ⟨899, 768, 6, 8, 56⟩,
  ⟨899, 770, 6, 10, 68⟩,
  ⟨900, 4, 8, 6, 32⟩,
  ⟨900, 128, 8, 8, 32⟩,
  ⟨900, 132, 8, 8, 48⟩,
  ⟨900, 256, 8, 8, 32⟩,
  ⟨900, 260, 8, 8, 48⟩,
  ⟨900, 512, 8, 8, 32⟩,
  ⟨900, 516, 8, 8, 50⟩,
  ⟨900, 640, 6, 8, 52⟩,
  ⟨900, 644, 6, 10, 54⟩,
  ⟨900, 768, 6, 10, 50⟩,
  ⟨900, 772, 6, 10, 52⟩,
  ⟨901, 1, 8, 6, 38⟩,
  ⟨901, 4, 8, 4, 38⟩,
  ⟨901, 5, 8, 6, 62⟩,
  ⟨901, 128, 8, 6, 40⟩,
  ⟨901, 129, 6, 6, 64⟩,
  ⟨901, 132, 6, 6, 62⟩,
  ⟨901, 133, 6, 8, 72⟩,
  ⟨901, 256, 6, 8, 40⟩,
  ⟨901, 260, 6, 8, 60⟩,
  ⟨901, 512, 6, 8, 40⟩,
  ⟨901, 513, 6, 8, 60⟩,
  ⟨901, 516, 6, 8, 60⟩,
  ⟨901, 517, 6, 8, 70⟩,
  ⟨901, 640, 6, 8, 60⟩,
  ⟨901, 641, 6, 8, 70⟩,
  ⟨901, 644, 6, 8, 68⟩,
  ⟨901, 645, 6, 10, 70⟩,
  ⟨901, 768, 6, 10, 58⟩,
  ⟨901, 772, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range896Keys : erdos1011PriceS10A5L9Range896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range896Domain 896 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 902) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range896Keys erdos1011PriceS10A5L9Range896Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range896
