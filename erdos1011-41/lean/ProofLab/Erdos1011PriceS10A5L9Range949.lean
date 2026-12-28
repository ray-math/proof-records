import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range949Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range949Table : List Erdos1011PriceWitness := [
  ⟨949, 1, 6, 4, 46⟩,
  ⟨949, 4, 6, 2, 44⟩,
  ⟨949, 5, 6, 4, 76⟩,
  ⟨949, 16, 6, 4, 46⟩,
  ⟨949, 17, 5, 6, 76⟩,
  ⟨949, 20, 6, 4, 76⟩,
  ⟨949, 21, 4, 6, 94⟩,
  ⟨949, 32, 6, 4, 46⟩,
  ⟨949, 33, 5, 6, 76⟩,
  ⟨949, 36, 6, 4, 74⟩,
  ⟨949, 37, 4, 6, 92⟩,
  ⟨949, 128, 6, 4, 46⟩,
  ⟨949, 129, 5, 6, 76⟩,
  ⟨949, 132, 6, 4, 74⟩,
  ⟨949, 133, 4, 6, 92⟩,
  ⟨949, 144, 5, 6, 76⟩,
  ⟨949, 145, 4, 6, 90⟩,
  ⟨949, 148, 4, 6, 92⟩,
  ⟨949, 149, 4, 6, 100⟩,
  ⟨949, 160, 5, 6, 78⟩,
  ⟨949, 161, 4, 6, 94⟩,
  ⟨949, 164, 4, 6, 94⟩,
  ⟨949, 165, 4, 6, 102⟩,
  ⟨949, 256, 6, 6, 46⟩,
  ⟨949, 260, 4, 6, 72⟩,
  ⟨949, 272, 4, 6, 72⟩,
  ⟨949, 276, 4, 6, 88⟩,
  ⟨949, 288, 4, 6, 72⟩,
  ⟨949, 292, 4, 6, 86⟩,
  ⟨949, 512, 6, 6, 46⟩,
  ⟨949, 513, 4, 6, 72⟩,
  ⟨949, 516, 4, 6, 72⟩,
  ⟨949, 517, 4, 6, 88⟩,
  ⟨949, 528, 4, 6, 72⟩,
  ⟨949, 529, 4, 8, 86⟩,
  ⟨949, 532, 4, 6, 88⟩,
  ⟨949, 533, 4, 8, 96⟩,
  ⟨949, 544, 4, 6, 72⟩,
  ⟨949, 545, 4, 8, 86⟩,
  ⟨949, 548, 4, 6, 86⟩,
  ⟨949, 549, 4, 8, 94⟩,
  ⟨949, 640, 4, 6, 72⟩,
  ⟨949, 641, 4, 8, 86⟩,
  ⟨949, 644, 4, 6, 86⟩,
  ⟨949, 645, 4, 8, 94⟩,
  ⟨949, 656, 4, 8, 86⟩,
  ⟨949, 657, 4, 8, 92⟩,
  ⟨949, 660, 4, 8, 94⟩,
  ⟨949, 661, 4, 8, 96⟩,
  ⟨949, 672, 4, 8, 88⟩,
  ⟨949, 673, 4, 8, 96⟩,
  ⟨949, 676, 4, 8, 96⟩,
  ⟨949, 677, 4, 8, 98⟩,
  ⟨949, 768, 4, 8, 66⟩,
  ⟨949, 772, 4, 8, 82⟩,
  ⟨949, 784, 3, 8, 82⟩,
  ⟨949, 788, 3, 8, 91⟩,
  ⟨949, 800, 3, 8, 80⟩,
  ⟨949, 804, 3, 8, 87⟩]

theorem erdos1011PriceS10A5L9Range949Keys : erdos1011PriceS10A5L9Range949Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range949Domain 949 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range949Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range949Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range949 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range949Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range949Keys erdos1011PriceS10A5L9Range949Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range949
