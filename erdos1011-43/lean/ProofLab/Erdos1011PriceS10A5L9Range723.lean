import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range723Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range723Table : List Erdos1011PriceWitness := [
  ⟨723, 1, 6, 6, 42⟩,
  ⟨723, 2, 6, 6, 42⟩,
  ⟨723, 16, 6, 4, 42⟩,
  ⟨723, 17, 6, 6, 66⟩,
  ⟨723, 18, 6, 6, 66⟩,
  ⟨723, 64, 6, 6, 42⟩,
  ⟨723, 65, 6, 6, 66⟩,
  ⟨723, 66, 6, 6, 68⟩,
  ⟨723, 80, 6, 6, 68⟩,
  ⟨723, 81, 6, 6, 82⟩,
  ⟨723, 82, 6, 8, 82⟩,
  ⟨723, 128, 6, 6, 42⟩,
  ⟨723, 129, 6, 6, 70⟩,
  ⟨723, 130, 6, 6, 68⟩,
  ⟨723, 144, 6, 6, 66⟩,
  ⟨723, 145, 6, 6, 84⟩,
  ⟨723, 146, 6, 6, 80⟩,
  ⟨723, 512, 6, 8, 40⟩,
  ⟨723, 513, 6, 8, 66⟩,
  ⟨723, 514, 4, 8, 64⟩,
  ⟨723, 528, 6, 8, 66⟩,
  ⟨723, 529, 4, 8, 78⟩,
  ⟨723, 530, 4, 8, 74⟩,
  ⟨723, 576, 6, 8, 66⟩,
  ⟨723, 577, 4, 8, 76⟩,
  ⟨723, 578, 4, 8, 74⟩,
  ⟨723, 592, 4, 8, 80⟩,
  ⟨723, 593, 4, 8, 82⟩,
  ⟨723, 594, 4, 8, 80⟩,
  ⟨723, 640, 6, 8, 66⟩,
  ⟨723, 641, 4, 8, 80⟩,
  ⟨723, 642, 4, 8, 74⟩,
  ⟨723, 656, 4, 8, 78⟩,
  ⟨723, 657, 4, 8, 84⟩,
  ⟨723, 658, 4, 8, 76⟩,
  ⟨724, 4, 8, 6, 40⟩,
  ⟨724, 16, 8, 4, 40⟩,
  ⟨724, 20, 8, 6, 62⟩,
  ⟨724, 64, 8, 6, 42⟩,
  ⟨724, 68, 8, 6, 64⟩,
  ⟨724, 80, 8, 6, 66⟩,
  ⟨724, 84, 8, 8, 74⟩,
  ⟨724, 128, 8, 8, 42⟩,
  ⟨724, 132, 8, 8, 66⟩,
  ⟨724, 144, 8, 6, 66⟩,
  ⟨724, 148, 8, 8, 74⟩,
  ⟨724, 512, 6, 8, 40⟩,
  ⟨724, 516, 6, 8, 60⟩,
  ⟨724, 528, 6, 8, 60⟩,
  ⟨724, 532, 6, 8, 68⟩,
  ⟨724, 576, 6, 8, 60⟩,
  ⟨724, 580, 6, 8, 68⟩,
  ⟨724, 592, 6, 8, 70⟩,
  ⟨724, 596, 6, 10, 68⟩,
  ⟨724, 640, 6, 10, 58⟩,
  ⟨724, 644, 4, 10, 68⟩,
  ⟨724, 656, 6, 8, 68⟩,
  ⟨724, 660, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range723Keys : erdos1011PriceS10A5L9Range723Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range723Domain 723 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range723Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range723Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range723 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range723Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range723Keys erdos1011PriceS10A5L9Range723Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range723
