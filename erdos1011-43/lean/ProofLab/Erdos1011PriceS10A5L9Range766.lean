import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range766Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range766Table : List Erdos1011PriceWitness := [
  ⟨766, 2, 4, 2, 32⟩,
  ⟨766, 4, 4, 4, 32⟩,
  ⟨766, 8, 4, 4, 32⟩,
  ⟨766, 10, 3, 5, 58⟩,
  ⟨766, 16, 4, 4, 32⟩,
  ⟨766, 18, 3, 5, 58⟩,
  ⟨766, 20, 3, 5, 58⟩,
  ⟨766, 32, 4, 4, 32⟩,
  ⟨766, 34, 3, 5, 58⟩,
  ⟨766, 36, 3, 5, 58⟩,
  ⟨766, 40, 3, 5, 58⟩,
  ⟨766, 42, 3, 6, 75⟩,
  ⟨766, 64, 4, 4, 32⟩,
  ⟨766, 66, 3, 5, 58⟩,
  ⟨766, 68, 3, 5, 58⟩,
  ⟨766, 72, 3, 5, 58⟩,
  ⟨766, 74, 3, 6, 75⟩,
  ⟨766, 80, 3, 5, 58⟩,
  ⟨766, 82, 3, 6, 75⟩,
  ⟨766, 84, 3, 7, 76⟩,
  ⟨766, 128, 4, 2, 32⟩,
  ⟨766, 130, 3, 4, 56⟩,
  ⟨766, 132, 3, 5, 58⟩,
  ⟨766, 136, 3, 5, 58⟩,
  ⟨766, 138, 3, 5, 73⟩,
  ⟨766, 144, 3, 5, 58⟩,
  ⟨766, 146, 3, 5, 73⟩,
  ⟨766, 148, 3, 6, 75⟩,
  ⟨766, 160, 3, 5, 58⟩,
  ⟨766, 162, 3, 5, 73⟩,
  ⟨766, 164, 3, 6, 75⟩,
  ⟨766, 168, 3, 6, 75⟩,
  ⟨766, 170, 3, 7, 87⟩,
  ⟨766, 512, 4, 4, 32⟩,
  ⟨766, 514, 3, 5, 58⟩,
  ⟨766, 516, 3, 5, 58⟩,
  ⟨766, 520, 3, 5, 58⟩,
  ⟨766, 522, 3, 6, 76⟩,
  ⟨766, 528, 3, 5, 58⟩,
  ⟨766, 530, 3, 6, 75⟩,
  ⟨766, 532, 3, 7, 76⟩,
  ⟨766, 544, 3, 5, 58⟩,
  ⟨766, 546, 3, 6, 75⟩,
  ⟨766, 548, 3, 6, 76⟩,
  ⟨766, 552, 3, 7, 76⟩,
  ⟨766, 554, 3, 8, 89⟩,
  ⟨766, 576, 3, 5, 58⟩,
  ⟨766, 578, 3, 6, 76⟩,
  ⟨766, 580, 3, 7, 76⟩,
  ⟨766, 584, 3, 6, 76⟩,
  ⟨766, 586, 3, 8, 89⟩,
  ⟨766, 592, 3, 7, 76⟩,
  ⟨766, 594, 3, 8, 89⟩,
  ⟨766, 596, 3, 8, 90⟩,
  ⟨766, 640, 3, 5, 58⟩,
  ⟨766, 642, 3, 5, 73⟩,
  ⟨766, 644, 3, 6, 76⟩,
  ⟨766, 648, 3, 6, 75⟩,
  ⟨766, 650, 3, 7, 87⟩,
  ⟨766, 656, 3, 6, 75⟩,
  ⟨766, 658, 3, 7, 87⟩,
  ⟨766, 660, 3, 8, 89⟩,
  ⟨766, 672, 3, 6, 76⟩,
  ⟨766, 674, 3, 7, 87⟩,
  ⟨766, 676, 3, 8, 89⟩,
  ⟨766, 680, 3, 8, 89⟩,
  ⟨766, 682, 3, 8, 97⟩]

theorem erdos1011PriceS10A5L9Range766Keys : erdos1011PriceS10A5L9Range766Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range766Domain 766 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range766Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range766Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range766 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range766Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range766Keys erdos1011PriceS10A5L9Range766Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range766
