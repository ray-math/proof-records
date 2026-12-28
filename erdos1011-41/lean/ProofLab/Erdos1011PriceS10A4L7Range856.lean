import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range856Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range856Table : List Erdos1011PriceWitness := [
  ⟨856, 8, 8, 8, 40⟩,
  ⟨856, 16, 8, 6, 40⟩,
  ⟨856, 64, 8, 6, 38⟩,
  ⟨856, 72, 8, 8, 64⟩,
  ⟨856, 80, 8, 8, 64⟩,
  ⟨856, 256, 8, 8, 40⟩,
  ⟨856, 264, 6, 8, 64⟩,
  ⟨856, 272, 8, 8, 64⟩,
  ⟨856, 320, 8, 8, 64⟩,
  ⟨856, 328, 6, 8, 72⟩,
  ⟨856, 336, 8, 8, 72⟩,
  ⟨856, 512, 8, 8, 40⟩,
  ⟨856, 520, 6, 8, 64⟩,
  ⟨856, 528, 8, 8, 64⟩,
  ⟨856, 576, 8, 8, 64⟩,
  ⟨856, 584, 6, 8, 72⟩,
  ⟨856, 592, 8, 8, 72⟩,
  ⟨856, 768, 6, 8, 58⟩,
  ⟨856, 776, 6, 8, 62⟩,
  ⟨856, 784, 6, 8, 64⟩,
  ⟨856, 832, 6, 8, 66⟩,
  ⟨856, 840, 6, 8, 58⟩,
  ⟨856, 848, 6, 8, 60⟩,
  ⟨857, 1, 6, 6, 48⟩,
  ⟨857, 8, 6, 6, 48⟩,
  ⟨857, 9, 6, 8, 72⟩,
  ⟨857, 16, 8, 6, 46⟩,
  ⟨857, 17, 6, 6, 74⟩,
  ⟨857, 64, 8, 6, 46⟩,
  ⟨857, 72, 6, 6, 74⟩,
  ⟨857, 80, 6, 6, 76⟩,
  ⟨857, 256, 6, 8, 46⟩,
  ⟨857, 257, 6, 8, 70⟩,
  ⟨857, 264, 6, 8, 70⟩,
  ⟨857, 265, 6, 8, 82⟩,
  ⟨857, 272, 6, 8, 72⟩,
  ⟨857, 273, 6, 8, 84⟩,
  ⟨857, 320, 6, 8, 72⟩,
  ⟨857, 328, 6, 8, 84⟩,
  ⟨857, 336, 6, 8, 86⟩,
  ⟨857, 512, 6, 8, 46⟩,
  ⟨857, 513, 6, 8, 70⟩,
  ⟨857, 520, 6, 8, 70⟩,
  ⟨857, 521, 6, 8, 82⟩,
  ⟨857, 528, 6, 8, 72⟩,
  ⟨857, 529, 6, 8, 84⟩,
  ⟨857, 576, 6, 8, 72⟩,
  ⟨857, 584, 6, 8, 84⟩,
  ⟨857, 592, 6, 8, 86⟩,
  ⟨857, 768, 6, 8, 68⟩,
  ⟨857, 769, 4, 8, 78⟩,
  ⟨857, 776, 4, 8, 78⟩,
  ⟨857, 777, 4, 8, 72⟩,
  ⟨857, 784, 6, 8, 82⟩,
  ⟨857, 785, 4, 8, 78⟩,
  ⟨857, 832, 6, 8, 82⟩,
  ⟨857, 840, 4, 8, 78⟩,
  ⟨857, 848, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range856Keys : erdos1011PriceS10A4L7Range856Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range856Domain 856 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range856Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range856Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range856 {R J : Nat}
    (hR : 856 ≤ R ∧ R < 858) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range856Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range856Keys erdos1011PriceS10A4L7Range856Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range856
