import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range896Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 8, 8, 24⟩,
  ⟨896, 256, 8, 8, 24⟩,
  ⟨896, 384, 8, 8, 32⟩,
  ⟨896, 512, 8, 8, 24⟩,
  ⟨896, 640, 8, 8, 32⟩,
  ⟨896, 768, 8, 8, 32⟩,
  ⟨896, 896, 0, 8, 24⟩,
  ⟨897, 1, 8, 6, 30⟩,
  ⟨897, 128, 8, 8, 32⟩,
  ⟨897, 129, 8, 8, 48⟩,
  ⟨897, 256, 8, 8, 32⟩,
  ⟨897, 257, 8, 8, 48⟩,
  ⟨897, 384, 6, 8, 48⟩,
  ⟨897, 385, 8, 8, 48⟩,
  ⟨897, 512, 8, 8, 32⟩,
  ⟨897, 513, 8, 8, 48⟩,
  ⟨897, 640, 6, 8, 48⟩,
  ⟨897, 641, 8, 8, 48⟩,
  ⟨897, 768, 6, 8, 48⟩,
  ⟨897, 769, 8, 8, 48⟩,
  ⟨897, 896, 4, 8, 42⟩,
  ⟨897, 897, 0, 8, 32⟩,
  ⟨898, 2, 8, 6, 30⟩,
  ⟨898, 128, 8, 8, 32⟩,
  ⟨898, 130, 8, 8, 48⟩,
  ⟨898, 256, 8, 8, 32⟩,
  ⟨898, 258, 8, 8, 48⟩,
  ⟨898, 384, 6, 8, 48⟩,
  ⟨898, 386, 8, 8, 48⟩,
  ⟨898, 512, 8, 8, 32⟩,
  ⟨898, 514, 8, 8, 48⟩,
  ⟨898, 640, 6, 8, 48⟩,
  ⟨898, 642, 8, 8, 48⟩,
  ⟨898, 768, 6, 8, 48⟩,
  ⟨898, 770, 8, 8, 48⟩,
  ⟨898, 896, 4, 8, 42⟩,
  ⟨898, 898, 0, 8, 32⟩,
  ⟨899, 1, 6, 6, 36⟩,
  ⟨899, 2, 6, 6, 36⟩,
  ⟨899, 128, 6, 6, 36⟩,
  ⟨899, 129, 6, 8, 56⟩,
  ⟨899, 130, 6, 8, 56⟩,
  ⟨899, 256, 6, 6, 36⟩,
  ⟨899, 257, 6, 8, 56⟩,
  ⟨899, 258, 6, 8, 56⟩,
  ⟨899, 384, 6, 8, 54⟩,
  ⟨899, 385, 6, 8, 62⟩,
  ⟨899, 386, 6, 8, 62⟩,
  ⟨899, 512, 6, 6, 36⟩,
  ⟨899, 513, 6, 8, 56⟩,
  ⟨899, 514, 6, 8, 56⟩,
  ⟨899, 640, 6, 8, 54⟩,
  ⟨899, 641, 6, 8, 62⟩,
  ⟨899, 642, 6, 8, 62⟩,
  ⟨899, 768, 6, 8, 54⟩,
  ⟨899, 769, 6, 8, 62⟩,
  ⟨899, 770, 6, 8, 62⟩,
  ⟨899, 896, 4, 8, 60⟩,
  ⟨899, 897, 4, 8, 54⟩,
  ⟨899, 898, 4, 8, 54⟩,
  ⟨900, 4, 8, 6, 30⟩,
  ⟨900, 128, 8, 8, 32⟩,
  ⟨900, 132, 8, 8, 48⟩,
  ⟨900, 256, 8, 8, 32⟩,
  ⟨900, 260, 8, 8, 48⟩,
  ⟨900, 384, 6, 8, 48⟩,
  ⟨900, 388, 8, 8, 48⟩,
  ⟨900, 512, 8, 8, 32⟩,
  ⟨900, 516, 8, 8, 48⟩,
  ⟨900, 640, 6, 8, 48⟩,
  ⟨900, 644, 8, 8, 48⟩,
  ⟨900, 768, 6, 8, 48⟩,
  ⟨900, 772, 8, 8, 48⟩,
  ⟨900, 896, 4, 8, 42⟩,
  ⟨900, 900, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range896Keys : erdos1011PriceS10A4L7Range896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range896Domain 896 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 901) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range896Keys erdos1011PriceS10A4L7Range896Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range896
