import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range749Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range749Table : List Erdos1011PriceWitness := [
  ⟨749, 1, 6, 2, 44⟩,
  ⟨749, 4, 6, 4, 46⟩,
  ⟨749, 5, 6, 4, 76⟩,
  ⟨749, 8, 6, 4, 46⟩,
  ⟨749, 9, 6, 4, 74⟩,
  ⟨749, 32, 6, 4, 46⟩,
  ⟨749, 33, 6, 4, 74⟩,
  ⟨749, 36, 5, 6, 76⟩,
  ⟨749, 37, 4, 6, 92⟩,
  ⟨749, 40, 5, 6, 78⟩,
  ⟨749, 41, 4, 6, 94⟩,
  ⟨749, 64, 6, 6, 46⟩,
  ⟨749, 65, 4, 6, 72⟩,
  ⟨749, 68, 4, 6, 72⟩,
  ⟨749, 69, 4, 6, 88⟩,
  ⟨749, 72, 4, 6, 72⟩,
  ⟨749, 73, 4, 6, 86⟩,
  ⟨749, 128, 6, 4, 46⟩,
  ⟨749, 129, 6, 4, 76⟩,
  ⟨749, 132, 5, 6, 76⟩,
  ⟨749, 133, 4, 6, 94⟩,
  ⟨749, 136, 5, 6, 76⟩,
  ⟨749, 137, 4, 6, 92⟩,
  ⟨749, 160, 5, 6, 76⟩,
  ⟨749, 161, 4, 6, 92⟩,
  ⟨749, 164, 4, 6, 90⟩,
  ⟨749, 165, 4, 6, 100⟩,
  ⟨749, 168, 4, 6, 94⟩,
  ⟨749, 169, 4, 6, 102⟩,
  ⟨749, 512, 6, 6, 46⟩,
  ⟨749, 513, 4, 6, 72⟩,
  ⟨749, 516, 4, 6, 72⟩,
  ⟨749, 517, 4, 6, 88⟩,
  ⟨749, 520, 4, 6, 72⟩,
  ⟨749, 521, 4, 6, 86⟩,
  ⟨749, 544, 4, 6, 72⟩,
  ⟨749, 545, 4, 6, 86⟩,
  ⟨749, 548, 4, 8, 86⟩,
  ⟨749, 549, 4, 8, 94⟩,
  ⟨749, 552, 4, 8, 88⟩,
  ⟨749, 553, 4, 8, 96⟩,
  ⟨749, 576, 4, 8, 66⟩,
  ⟨749, 577, 4, 8, 82⟩,
  ⟨749, 580, 3, 8, 82⟩,
  ⟨749, 581, 3, 8, 91⟩,
  ⟨749, 584, 3, 8, 80⟩,
  ⟨749, 585, 3, 8, 87⟩,
  ⟨749, 640, 4, 6, 72⟩,
  ⟨749, 641, 4, 6, 88⟩,
  ⟨749, 644, 4, 8, 86⟩,
  ⟨749, 645, 4, 8, 96⟩,
  ⟨749, 648, 4, 8, 86⟩,
  ⟨749, 649, 4, 8, 94⟩,
  ⟨749, 672, 4, 8, 86⟩,
  ⟨749, 673, 4, 8, 94⟩,
  ⟨749, 676, 4, 8, 92⟩,
  ⟨749, 677, 4, 8, 96⟩,
  ⟨749, 680, 4, 8, 96⟩,
  ⟨749, 681, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range749Keys : erdos1011PriceS10A5L9Range749Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range749Domain 749 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range749Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range749Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range749 {R J : Nat}
    (hR : 749 ≤ R ∧ R < 750) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range749Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range749Keys erdos1011PriceS10A5L9Range749Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range749
