import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range885Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range885Table : List Erdos1011PriceWitness := [
  ⟨885, 1, 6, 4, 46⟩,
  ⟨885, 4, 6, 2, 44⟩,
  ⟨885, 5, 6, 4, 76⟩,
  ⟨885, 16, 6, 4, 46⟩,
  ⟨885, 17, 5, 6, 76⟩,
  ⟨885, 20, 6, 4, 76⟩,
  ⟨885, 21, 4, 6, 94⟩,
  ⟨885, 32, 6, 6, 46⟩,
  ⟨885, 33, 4, 6, 72⟩,
  ⟨885, 36, 4, 6, 72⟩,
  ⟨885, 37, 4, 6, 88⟩,
  ⟨885, 64, 6, 4, 46⟩,
  ⟨885, 65, 5, 6, 76⟩,
  ⟨885, 68, 6, 4, 74⟩,
  ⟨885, 69, 4, 6, 92⟩,
  ⟨885, 80, 5, 6, 76⟩,
  ⟨885, 81, 4, 6, 90⟩,
  ⟨885, 84, 4, 6, 92⟩,
  ⟨885, 85, 4, 6, 100⟩,
  ⟨885, 256, 6, 4, 46⟩,
  ⟨885, 260, 6, 4, 74⟩,
  ⟨885, 272, 5, 6, 76⟩,
  ⟨885, 276, 4, 6, 92⟩,
  ⟨885, 288, 4, 6, 72⟩,
  ⟨885, 292, 4, 6, 86⟩,
  ⟨885, 320, 5, 6, 78⟩,
  ⟨885, 324, 4, 6, 94⟩,
  ⟨885, 336, 4, 6, 94⟩,
  ⟨885, 340, 4, 6, 102⟩,
  ⟨885, 512, 6, 6, 46⟩,
  ⟨885, 513, 4, 6, 72⟩,
  ⟨885, 516, 4, 6, 72⟩,
  ⟨885, 517, 4, 6, 88⟩,
  ⟨885, 528, 4, 6, 72⟩,
  ⟨885, 529, 4, 8, 86⟩,
  ⟨885, 532, 4, 6, 88⟩,
  ⟨885, 533, 4, 8, 96⟩,
  ⟨885, 544, 4, 8, 66⟩,
  ⟨885, 545, 3, 8, 82⟩,
  ⟨885, 548, 4, 8, 82⟩,
  ⟨885, 549, 3, 8, 91⟩,
  ⟨885, 576, 4, 6, 72⟩,
  ⟨885, 577, 4, 8, 86⟩,
  ⟨885, 580, 4, 6, 86⟩,
  ⟨885, 581, 4, 8, 94⟩,
  ⟨885, 592, 4, 8, 86⟩,
  ⟨885, 593, 4, 8, 92⟩,
  ⟨885, 596, 4, 8, 94⟩,
  ⟨885, 597, 4, 8, 96⟩,
  ⟨885, 768, 4, 6, 72⟩,
  ⟨885, 772, 4, 6, 86⟩,
  ⟨885, 784, 4, 8, 86⟩,
  ⟨885, 788, 4, 8, 94⟩,
  ⟨885, 800, 3, 8, 80⟩,
  ⟨885, 804, 3, 8, 87⟩,
  ⟨885, 832, 4, 8, 88⟩,
  ⟨885, 836, 4, 8, 96⟩,
  ⟨885, 848, 4, 8, 96⟩,
  ⟨885, 852, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range885Keys : erdos1011PriceS10A5L9Range885Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range885Domain 885 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range885Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range885Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range885 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range885Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range885Keys erdos1011PriceS10A5L9Range885Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range885
