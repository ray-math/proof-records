import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range856Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range856Table : List Erdos1011PriceWitness := [
  ⟨856, 8, 8, 8, 40⟩,
  ⟨856, 16, 8, 6, 40⟩,
  ⟨856, 64, 8, 4, 38⟩,
  ⟨856, 72, 6, 6, 64⟩,
  ⟨856, 80, 8, 6, 64⟩,
  ⟨856, 256, 8, 6, 38⟩,
  ⟨856, 264, 6, 8, 64⟩,
  ⟨856, 272, 8, 6, 62⟩,
  ⟨856, 320, 8, 6, 60⟩,
  ⟨856, 328, 6, 8, 72⟩,
  ⟨856, 336, 8, 8, 72⟩,
  ⟨856, 512, 6, 8, 38⟩,
  ⟨856, 520, 6, 8, 54⟩,
  ⟨856, 528, 6, 8, 56⟩,
  ⟨856, 576, 6, 8, 58⟩,
  ⟨856, 584, 6, 8, 62⟩,
  ⟨856, 592, 6, 8, 64⟩,
  ⟨856, 768, 6, 8, 58⟩,
  ⟨856, 776, 4, 8, 62⟩,
  ⟨856, 784, 6, 8, 64⟩,
  ⟨856, 832, 6, 8, 66⟩,
  ⟨856, 840, 6, 8, 58⟩,
  ⟨856, 848, 6, 8, 60⟩,
  ⟨857, 1, 6, 6, 44⟩,
  ⟨857, 8, 6, 6, 44⟩,
  ⟨857, 9, 6, 8, 68⟩,
  ⟨857, 16, 6, 6, 44⟩,
  ⟨857, 17, 6, 6, 70⟩,
  ⟨857, 64, 6, 4, 42⟩,
  ⟨857, 65, 6, 6, 68⟩,
  ⟨857, 72, 6, 6, 68⟩,
  ⟨857, 73, 6, 6, 82⟩,
  ⟨857, 80, 6, 6, 68⟩,
  ⟨857, 81, 6, 6, 84⟩,
  ⟨857, 256, 6, 6, 44⟩,
  ⟨857, 264, 6, 6, 70⟩,
  ⟨857, 272, 6, 6, 68⟩,
  ⟨857, 320, 6, 6, 68⟩,
  ⟨857, 328, 6, 6, 84⟩,
  ⟨857, 336, 6, 6, 84⟩,
  ⟨857, 512, 6, 8, 42⟩,
  ⟨857, 513, 4, 8, 66⟩,
  ⟨857, 520, 4, 8, 66⟩,
  ⟨857, 521, 4, 8, 68⟩,
  ⟨857, 528, 6, 8, 68⟩,
  ⟨857, 529, 4, 8, 74⟩,
  ⟨857, 576, 6, 6, 68⟩,
  ⟨857, 577, 4, 8, 78⟩,
  ⟨857, 584, 4, 8, 78⟩,
  ⟨857, 585, 4, 8, 72⟩,
  ⟨857, 592, 6, 8, 82⟩,
  ⟨857, 593, 4, 8, 78⟩,
  ⟨857, 768, 6, 8, 68⟩,
  ⟨857, 776, 4, 8, 74⟩,
  ⟨857, 784, 4, 8, 80⟩,
  ⟨857, 832, 6, 8, 82⟩,
  ⟨857, 840, 4, 8, 78⟩,
  ⟨857, 848, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range856Keys : erdos1011PriceS10A4L9Range856Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range856Domain 856 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range856Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range856Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range856 {R J : Nat}
    (hR : 856 ≤ R ∧ R < 858) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range856Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range856Keys erdos1011PriceS10A4L9Range856Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range856
