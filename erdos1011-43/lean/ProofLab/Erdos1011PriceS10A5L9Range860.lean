import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range860Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range860Table : List Erdos1011PriceWitness := [
  ⟨860, 4, 6, 6, 46⟩,
  ⟨860, 8, 6, 8, 44⟩,
  ⟨860, 16, 6, 6, 46⟩,
  ⟨860, 20, 6, 6, 72⟩,
  ⟨860, 64, 6, 4, 44⟩,
  ⟨860, 68, 6, 6, 70⟩,
  ⟨860, 72, 6, 6, 70⟩,
  ⟨860, 80, 6, 6, 70⟩,
  ⟨860, 84, 6, 6, 86⟩,
  ⟨860, 256, 6, 4, 46⟩,
  ⟨860, 260, 6, 6, 70⟩,
  ⟨860, 264, 6, 8, 70⟩,
  ⟨860, 272, 6, 6, 70⟩,
  ⟨860, 276, 6, 6, 84⟩,
  ⟨860, 320, 6, 4, 70⟩,
  ⟨860, 324, 6, 6, 82⟩,
  ⟨860, 328, 6, 8, 84⟩,
  ⟨860, 336, 6, 6, 84⟩,
  ⟨860, 340, 6, 8, 88⟩,
  ⟨860, 512, 6, 8, 44⟩,
  ⟨860, 516, 6, 8, 70⟩,
  ⟨860, 520, 4, 8, 68⟩,
  ⟨860, 528, 6, 8, 70⟩,
  ⟨860, 532, 4, 8, 84⟩,
  ⟨860, 576, 6, 6, 70⟩,
  ⟨860, 580, 6, 8, 84⟩,
  ⟨860, 584, 4, 8, 80⟩,
  ⟨860, 592, 6, 8, 84⟩,
  ⟨860, 596, 4, 8, 90⟩,
  ⟨860, 768, 6, 8, 70⟩,
  ⟨860, 772, 4, 8, 84⟩,
  ⟨860, 776, 4, 8, 80⟩,
  ⟨860, 784, 6, 8, 84⟩,
  ⟨860, 788, 4, 8, 86⟩,
  ⟨860, 832, 6, 8, 84⟩,
  ⟨860, 836, 6, 8, 86⟩,
  ⟨860, 840, 4, 8, 86⟩,
  ⟨860, 848, 6, 8, 88⟩,
  ⟨860, 852, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range860Keys : erdos1011PriceS10A5L9Range860Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range860Domain 860 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range860Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range860Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range860 {R J : Nat}
    (hR : 860 ≤ R ∧ R < 861) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range860Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range860Keys erdos1011PriceS10A5L9Range860Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range860
