import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range942Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range942Table : List Erdos1011PriceWitness := [
  ⟨942, 2, 6, 4, 46⟩,
  ⟨942, 4, 6, 6, 46⟩,
  ⟨942, 8, 6, 4, 46⟩,
  ⟨942, 10, 5, 6, 76⟩,
  ⟨942, 32, 6, 2, 44⟩,
  ⟨942, 34, 6, 4, 74⟩,
  ⟨942, 36, 4, 6, 72⟩,
  ⟨942, 40, 6, 4, 76⟩,
  ⟨942, 42, 4, 6, 92⟩,
  ⟨942, 128, 6, 4, 46⟩,
  ⟨942, 130, 5, 6, 76⟩,
  ⟨942, 132, 4, 6, 72⟩,
  ⟨942, 136, 5, 6, 76⟩,
  ⟨942, 138, 4, 6, 90⟩,
  ⟨942, 160, 6, 4, 76⟩,
  ⟨942, 162, 4, 6, 92⟩,
  ⟨942, 164, 4, 6, 88⟩,
  ⟨942, 168, 4, 6, 94⟩,
  ⟨942, 170, 4, 6, 100⟩,
  ⟨942, 256, 6, 4, 46⟩,
  ⟨942, 258, 5, 6, 78⟩,
  ⟨942, 260, 4, 6, 72⟩,
  ⟨942, 264, 5, 6, 76⟩,
  ⟨942, 266, 4, 6, 94⟩,
  ⟨942, 288, 6, 4, 74⟩,
  ⟨942, 290, 4, 6, 94⟩,
  ⟨942, 292, 4, 6, 86⟩,
  ⟨942, 296, 4, 6, 92⟩,
  ⟨942, 298, 4, 6, 102⟩,
  ⟨942, 512, 6, 6, 46⟩,
  ⟨942, 514, 4, 6, 72⟩,
  ⟨942, 516, 4, 8, 66⟩,
  ⟨942, 520, 4, 6, 72⟩,
  ⟨942, 522, 4, 8, 86⟩,
  ⟨942, 544, 4, 6, 72⟩,
  ⟨942, 546, 4, 6, 86⟩,
  ⟨942, 548, 4, 8, 82⟩,
  ⟨942, 552, 4, 6, 88⟩,
  ⟨942, 554, 4, 8, 94⟩,
  ⟨942, 640, 4, 6, 72⟩,
  ⟨942, 642, 4, 8, 86⟩,
  ⟨942, 644, 3, 8, 82⟩,
  ⟨942, 648, 4, 8, 86⟩,
  ⟨942, 650, 4, 8, 92⟩,
  ⟨942, 672, 4, 6, 88⟩,
  ⟨942, 674, 4, 8, 94⟩,
  ⟨942, 676, 3, 8, 91⟩,
  ⟨942, 680, 4, 8, 96⟩,
  ⟨942, 682, 4, 8, 96⟩,
  ⟨942, 768, 4, 6, 72⟩,
  ⟨942, 770, 4, 8, 88⟩,
  ⟨942, 772, 3, 8, 80⟩,
  ⟨942, 776, 4, 8, 86⟩,
  ⟨942, 778, 4, 8, 96⟩,
  ⟨942, 800, 4, 6, 86⟩,
  ⟨942, 802, 4, 8, 96⟩,
  ⟨942, 804, 3, 8, 87⟩,
  ⟨942, 808, 4, 8, 94⟩,
  ⟨942, 810, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range942Keys : erdos1011PriceS10A5L9Range942Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range942Domain 942 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range942Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range942Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range942 {R J : Nat}
    (hR : 942 ≤ R ∧ R < 943) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range942Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range942Keys erdos1011PriceS10A5L9Range942Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range942
