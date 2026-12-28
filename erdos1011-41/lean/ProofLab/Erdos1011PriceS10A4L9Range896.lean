import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range896Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 8, 8, 24⟩,
  ⟨896, 256, 8, 8, 24⟩,
  ⟨896, 512, 8, 8, 24⟩,
  ⟨896, 640, 8, 8, 32⟩,
  ⟨896, 768, 8, 8, 32⟩,
  ⟨897, 1, 8, 6, 32⟩,
  ⟨897, 128, 8, 6, 32⟩,
  ⟨897, 129, 8, 8, 48⟩,
  ⟨897, 256, 8, 8, 32⟩,
  ⟨897, 512, 8, 8, 32⟩,
  ⟨897, 513, 8, 8, 48⟩,
  ⟨897, 640, 8, 8, 48⟩,
  ⟨897, 641, 8, 8, 48⟩,
  ⟨897, 768, 6, 8, 44⟩,
  ⟨898, 2, 8, 6, 30⟩,
  ⟨898, 128, 8, 8, 32⟩,
  ⟨898, 130, 8, 8, 48⟩,
  ⟨898, 256, 8, 6, 32⟩,
  ⟨898, 258, 8, 8, 48⟩,
  ⟨898, 512, 8, 8, 32⟩,
  ⟨898, 514, 6, 8, 48⟩,
  ⟨898, 640, 6, 8, 42⟩,
  ⟨898, 642, 6, 8, 44⟩,
  ⟨898, 768, 6, 8, 46⟩,
  ⟨898, 770, 6, 8, 48⟩,
  ⟨899, 1, 6, 6, 36⟩,
  ⟨899, 2, 6, 6, 36⟩,
  ⟨899, 128, 6, 6, 36⟩,
  ⟨899, 129, 6, 8, 56⟩,
  ⟨899, 130, 6, 6, 56⟩,
  ⟨899, 256, 6, 6, 36⟩,
  ⟨899, 258, 6, 8, 56⟩,
  ⟨899, 512, 6, 6, 36⟩,
  ⟨899, 513, 6, 8, 54⟩,
  ⟨899, 514, 6, 8, 56⟩,
  ⟨899, 640, 6, 8, 56⟩,
  ⟨899, 641, 6, 8, 62⟩,
  ⟨899, 642, 6, 8, 64⟩,
  ⟨899, 768, 6, 8, 54⟩,
  ⟨899, 770, 6, 8, 62⟩,
  ⟨900, 4, 8, 6, 32⟩,
  ⟨900, 128, 8, 8, 32⟩,
  ⟨900, 132, 8, 8, 48⟩,
  ⟨900, 256, 8, 8, 32⟩,
  ⟨900, 260, 8, 8, 48⟩,
  ⟨900, 512, 8, 8, 32⟩,
  ⟨900, 516, 8, 8, 48⟩,
  ⟨900, 640, 6, 8, 48⟩,
  ⟨900, 644, 6, 8, 48⟩,
  ⟨900, 768, 6, 8, 46⟩,
  ⟨900, 772, 6, 8, 46⟩,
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
  ⟨901, 517, 6, 8, 68⟩,
  ⟨901, 640, 6, 8, 58⟩,
  ⟨901, 641, 6, 8, 66⟩,
  ⟨901, 644, 6, 8, 66⟩,
  ⟨901, 645, 6, 8, 62⟩,
  ⟨901, 768, 6, 8, 54⟩,
  ⟨901, 772, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L9Range896Keys : erdos1011PriceS10A4L9Range896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range896Domain 896 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 902) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range896Keys erdos1011PriceS10A4L9Range896Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range896
