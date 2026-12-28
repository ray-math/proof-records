import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range861Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range861Table : List Erdos1011PriceWitness := [
  ⟨861, 1, 6, 4, 46⟩,
  ⟨861, 4, 6, 4, 46⟩,
  ⟨861, 5, 5, 6, 78⟩,
  ⟨861, 8, 6, 6, 46⟩,
  ⟨861, 9, 4, 6, 72⟩,
  ⟨861, 16, 6, 4, 46⟩,
  ⟨861, 17, 5, 6, 76⟩,
  ⟨861, 20, 5, 6, 76⟩,
  ⟨861, 21, 4, 6, 94⟩,
  ⟨861, 64, 6, 2, 44⟩,
  ⟨861, 65, 6, 4, 74⟩,
  ⟨861, 68, 6, 4, 74⟩,
  ⟨861, 69, 4, 6, 94⟩,
  ⟨861, 72, 4, 6, 72⟩,
  ⟨861, 73, 4, 6, 86⟩,
  ⟨861, 80, 6, 4, 76⟩,
  ⟨861, 81, 4, 6, 92⟩,
  ⟨861, 84, 4, 6, 92⟩,
  ⟨861, 85, 4, 6, 102⟩,
  ⟨861, 256, 6, 4, 46⟩,
  ⟨861, 260, 5, 6, 76⟩,
  ⟨861, 264, 4, 6, 72⟩,
  ⟨861, 272, 5, 6, 76⟩,
  ⟨861, 276, 4, 6, 90⟩,
  ⟨861, 320, 6, 4, 76⟩,
  ⟨861, 324, 4, 6, 92⟩,
  ⟨861, 328, 4, 6, 88⟩,
  ⟨861, 336, 4, 6, 94⟩,
  ⟨861, 340, 4, 6, 100⟩,
  ⟨861, 512, 6, 6, 46⟩,
  ⟨861, 513, 4, 6, 72⟩,
  ⟨861, 516, 4, 6, 72⟩,
  ⟨861, 517, 4, 8, 88⟩,
  ⟨861, 520, 4, 8, 66⟩,
  ⟨861, 521, 3, 8, 80⟩,
  ⟨861, 528, 4, 6, 72⟩,
  ⟨861, 529, 4, 8, 86⟩,
  ⟨861, 532, 4, 8, 86⟩,
  ⟨861, 533, 4, 8, 96⟩,
  ⟨861, 576, 4, 6, 72⟩,
  ⟨861, 577, 4, 6, 86⟩,
  ⟨861, 580, 4, 6, 86⟩,
  ⟨861, 581, 4, 8, 96⟩,
  ⟨861, 584, 4, 8, 82⟩,
  ⟨861, 585, 3, 8, 87⟩,
  ⟨861, 592, 4, 6, 88⟩,
  ⟨861, 593, 4, 8, 94⟩,
  ⟨861, 596, 4, 8, 94⟩,
  ⟨861, 597, 4, 8, 98⟩,
  ⟨861, 768, 4, 6, 72⟩,
  ⟨861, 772, 4, 8, 86⟩,
  ⟨861, 776, 3, 8, 82⟩,
  ⟨861, 784, 4, 8, 86⟩,
  ⟨861, 788, 4, 8, 92⟩,
  ⟨861, 832, 4, 6, 88⟩,
  ⟨861, 836, 4, 8, 94⟩,
  ⟨861, 840, 3, 8, 91⟩,
  ⟨861, 848, 4, 8, 96⟩,
  ⟨861, 852, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range861Keys : erdos1011PriceS10A5L9Range861Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range861Domain 861 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range861Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range861Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range861 {R J : Nat}
    (hR : 861 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range861Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range861Keys erdos1011PriceS10A5L9Range861Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range861
