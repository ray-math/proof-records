import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range733Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range733Table : List Erdos1011PriceWitness := [
  ⟨733, 1, 6, 2, 44⟩,
  ⟨733, 4, 6, 4, 46⟩,
  ⟨733, 5, 6, 4, 76⟩,
  ⟨733, 8, 6, 6, 46⟩,
  ⟨733, 9, 4, 6, 72⟩,
  ⟨733, 16, 6, 4, 46⟩,
  ⟨733, 17, 6, 4, 74⟩,
  ⟨733, 20, 5, 6, 76⟩,
  ⟨733, 21, 4, 6, 92⟩,
  ⟨733, 64, 6, 4, 46⟩,
  ⟨733, 65, 6, 4, 74⟩,
  ⟨733, 68, 5, 6, 76⟩,
  ⟨733, 69, 4, 6, 92⟩,
  ⟨733, 72, 4, 6, 72⟩,
  ⟨733, 73, 4, 6, 86⟩,
  ⟨733, 80, 5, 6, 78⟩,
  ⟨733, 81, 4, 6, 94⟩,
  ⟨733, 84, 4, 6, 94⟩,
  ⟨733, 85, 4, 6, 102⟩,
  ⟨733, 128, 6, 4, 46⟩,
  ⟨733, 129, 6, 4, 76⟩,
  ⟨733, 132, 5, 6, 76⟩,
  ⟨733, 133, 4, 6, 94⟩,
  ⟨733, 136, 4, 6, 72⟩,
  ⟨733, 137, 4, 6, 88⟩,
  ⟨733, 144, 5, 6, 76⟩,
  ⟨733, 145, 4, 6, 92⟩,
  ⟨733, 148, 4, 6, 90⟩,
  ⟨733, 149, 4, 6, 100⟩,
  ⟨733, 512, 6, 6, 46⟩,
  ⟨733, 513, 4, 6, 72⟩,
  ⟨733, 516, 4, 6, 72⟩,
  ⟨733, 517, 4, 6, 88⟩,
  ⟨733, 520, 4, 8, 66⟩,
  ⟨733, 521, 4, 8, 82⟩,
  ⟨733, 528, 4, 6, 72⟩,
  ⟨733, 529, 4, 6, 86⟩,
  ⟨733, 532, 4, 8, 86⟩,
  ⟨733, 533, 4, 8, 94⟩,
  ⟨733, 576, 4, 6, 72⟩,
  ⟨733, 577, 4, 6, 86⟩,
  ⟨733, 580, 4, 8, 86⟩,
  ⟨733, 581, 4, 8, 94⟩,
  ⟨733, 584, 3, 8, 80⟩,
  ⟨733, 585, 3, 8, 87⟩,
  ⟨733, 592, 4, 8, 88⟩,
  ⟨733, 593, 4, 8, 96⟩,
  ⟨733, 596, 4, 8, 96⟩,
  ⟨733, 597, 4, 8, 98⟩,
  ⟨733, 640, 4, 6, 72⟩,
  ⟨733, 641, 4, 6, 88⟩,
  ⟨733, 644, 4, 8, 86⟩,
  ⟨733, 645, 4, 8, 96⟩,
  ⟨733, 648, 3, 8, 82⟩,
  ⟨733, 649, 3, 8, 91⟩,
  ⟨733, 656, 4, 8, 86⟩,
  ⟨733, 657, 4, 8, 94⟩,
  ⟨733, 660, 4, 8, 92⟩,
  ⟨733, 661, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range733Keys : erdos1011PriceS10A5L9Range733Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range733Domain 733 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range733Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range733Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range733 {R J : Nat}
    (hR : 733 ≤ R ∧ R < 734) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range733Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range733Keys erdos1011PriceS10A5L9Range733Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range733
