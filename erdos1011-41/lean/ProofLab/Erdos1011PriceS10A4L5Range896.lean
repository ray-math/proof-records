import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range896Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 8, 8, 24⟩,
  ⟨896, 256, 8, 8, 24⟩,
  ⟨896, 384, 8, 8, 32⟩,
  ⟨896, 512, 8, 8, 24⟩,
  ⟨896, 640, 8, 8, 32⟩,
  ⟨896, 768, 8, 8, 32⟩,
  ⟨896, 896, 0, 8, 24⟩,
  ⟨897, 1, 8, 8, 32⟩,
  ⟨897, 128, 8, 8, 32⟩,
  ⟨897, 129, 8, 8, 48⟩,
  ⟨897, 256, 8, 8, 32⟩,
  ⟨897, 257, 8, 8, 48⟩,
  ⟨897, 384, 8, 8, 48⟩,
  ⟨897, 385, 8, 8, 48⟩,
  ⟨897, 512, 8, 8, 32⟩,
  ⟨897, 513, 8, 8, 48⟩,
  ⟨897, 640, 8, 8, 48⟩,
  ⟨897, 641, 8, 8, 48⟩,
  ⟨897, 768, 8, 8, 48⟩,
  ⟨897, 769, 8, 8, 48⟩,
  ⟨897, 896, 6, 8, 46⟩,
  ⟨897, 897, 0, 8, 32⟩,
  ⟨898, 2, 8, 8, 32⟩,
  ⟨898, 128, 8, 8, 32⟩,
  ⟨898, 130, 8, 8, 48⟩,
  ⟨898, 256, 8, 8, 32⟩,
  ⟨898, 258, 8, 8, 48⟩,
  ⟨898, 384, 8, 8, 48⟩,
  ⟨898, 386, 8, 8, 48⟩,
  ⟨898, 512, 8, 8, 32⟩,
  ⟨898, 514, 8, 8, 48⟩,
  ⟨898, 640, 8, 8, 48⟩,
  ⟨898, 642, 8, 8, 48⟩,
  ⟨898, 768, 8, 8, 48⟩,
  ⟨898, 770, 8, 8, 48⟩,
  ⟨898, 896, 6, 8, 46⟩,
  ⟨898, 898, 0, 8, 32⟩,
  ⟨899, 1, 8, 8, 40⟩,
  ⟨899, 2, 8, 8, 40⟩,
  ⟨899, 128, 8, 8, 40⟩,
  ⟨899, 129, 8, 8, 64⟩,
  ⟨899, 130, 8, 8, 64⟩,
  ⟨899, 256, 8, 8, 40⟩,
  ⟨899, 257, 8, 8, 64⟩,
  ⟨899, 258, 8, 8, 64⟩,
  ⟨899, 384, 8, 8, 64⟩,
  ⟨899, 385, 8, 8, 72⟩,
  ⟨899, 386, 8, 8, 72⟩,
  ⟨899, 512, 8, 8, 40⟩,
  ⟨899, 513, 8, 8, 64⟩,
  ⟨899, 514, 8, 8, 64⟩,
  ⟨899, 640, 8, 8, 64⟩,
  ⟨899, 641, 8, 8, 72⟩,
  ⟨899, 642, 8, 8, 72⟩,
  ⟨899, 768, 8, 8, 64⟩,
  ⟨899, 769, 8, 8, 72⟩,
  ⟨899, 770, 8, 8, 72⟩,
  ⟨899, 896, 6, 8, 68⟩,
  ⟨899, 897, 6, 8, 60⟩,
  ⟨899, 898, 6, 8, 60⟩,
  ⟨900, 4, 8, 8, 32⟩,
  ⟨900, 128, 8, 8, 32⟩,
  ⟨900, 132, 8, 8, 48⟩,
  ⟨900, 256, 8, 8, 32⟩,
  ⟨900, 260, 8, 8, 48⟩,
  ⟨900, 384, 8, 8, 48⟩,
  ⟨900, 388, 8, 8, 48⟩,
  ⟨900, 512, 8, 8, 32⟩,
  ⟨900, 516, 8, 8, 48⟩,
  ⟨900, 640, 8, 8, 48⟩,
  ⟨900, 644, 8, 8, 48⟩,
  ⟨900, 768, 8, 8, 48⟩,
  ⟨900, 772, 8, 8, 48⟩,
  ⟨900, 896, 6, 8, 46⟩,
  ⟨900, 900, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range896Keys : erdos1011PriceS10A4L5Range896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range896Domain 896 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 901) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range896Keys erdos1011PriceS10A4L5Range896Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range896
