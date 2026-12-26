import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range639Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range639Table : List Erdos1011PriceWitness := [
  ⟨639, 1, 4, 2, 32⟩,
  ⟨639, 2, 4, 4, 32⟩,
  ⟨639, 4, 4, 4, 32⟩,
  ⟨639, 5, 3, 5, 58⟩,
  ⟨639, 8, 4, 4, 32⟩,
  ⟨639, 9, 3, 5, 58⟩,
  ⟨639, 10, 3, 5, 58⟩,
  ⟨639, 16, 4, 4, 32⟩,
  ⟨639, 17, 3, 5, 58⟩,
  ⟨639, 18, 3, 5, 58⟩,
  ⟨639, 20, 3, 5, 58⟩,
  ⟨639, 21, 3, 6, 75⟩,
  ⟨639, 32, 4, 4, 32⟩,
  ⟨639, 33, 3, 5, 58⟩,
  ⟨639, 34, 3, 5, 58⟩,
  ⟨639, 36, 3, 5, 58⟩,
  ⟨639, 37, 3, 6, 75⟩,
  ⟨639, 40, 3, 5, 58⟩,
  ⟨639, 41, 3, 6, 75⟩,
  ⟨639, 42, 3, 7, 76⟩,
  ⟨639, 64, 4, 2, 32⟩,
  ⟨639, 65, 3, 4, 56⟩,
  ⟨639, 66, 3, 5, 58⟩,
  ⟨639, 68, 3, 5, 58⟩,
  ⟨639, 69, 3, 5, 73⟩,
  ⟨639, 72, 3, 5, 58⟩,
  ⟨639, 73, 3, 5, 73⟩,
  ⟨639, 74, 3, 6, 75⟩,
  ⟨639, 80, 3, 5, 58⟩,
  ⟨639, 81, 3, 5, 73⟩,
  ⟨639, 82, 3, 6, 75⟩,
  ⟨639, 84, 3, 6, 75⟩,
  ⟨639, 85, 3, 7, 87⟩,
  ⟨639, 512, 4, 4, 32⟩,
  ⟨639, 513, 3, 5, 58⟩,
  ⟨639, 514, 3, 5, 58⟩,
  ⟨639, 516, 3, 5, 58⟩,
  ⟨639, 517, 3, 6, 76⟩,
  ⟨639, 520, 3, 5, 58⟩,
  ⟨639, 521, 3, 6, 75⟩,
  ⟨639, 522, 3, 7, 76⟩,
  ⟨639, 528, 3, 5, 58⟩,
  ⟨639, 529, 3, 6, 75⟩,
  ⟨639, 530, 3, 6, 76⟩,
  ⟨639, 532, 3, 7, 76⟩,
  ⟨639, 533, 3, 8, 89⟩,
  ⟨639, 544, 3, 5, 58⟩,
  ⟨639, 545, 3, 6, 76⟩,
  ⟨639, 546, 3, 7, 76⟩,
  ⟨639, 548, 3, 6, 76⟩,
  ⟨639, 549, 3, 8, 89⟩,
  ⟨639, 552, 3, 7, 76⟩,
  ⟨639, 553, 3, 8, 89⟩,
  ⟨639, 554, 3, 8, 90⟩,
  ⟨639, 576, 3, 5, 58⟩,
  ⟨639, 577, 3, 5, 73⟩,
  ⟨639, 578, 3, 6, 76⟩,
  ⟨639, 580, 3, 6, 75⟩,
  ⟨639, 581, 3, 7, 87⟩,
  ⟨639, 584, 3, 6, 75⟩,
  ⟨639, 585, 3, 7, 87⟩,
  ⟨639, 586, 3, 8, 89⟩,
  ⟨639, 592, 3, 6, 76⟩,
  ⟨639, 593, 3, 7, 87⟩,
  ⟨639, 594, 3, 8, 89⟩,
  ⟨639, 596, 3, 8, 89⟩,
  ⟨639, 597, 3, 8, 97⟩,
  ⟨640, 128, 10, 8, 18⟩,
  ⟨640, 512, 8, 10, 18⟩,
  ⟨640, 640, 0, 10, 20⟩,
  ⟨641, 1, 10, 6, 28⟩,
  ⟨641, 128, 10, 6, 28⟩,
  ⟨641, 129, 10, 8, 36⟩,
  ⟨641, 512, 6, 10, 26⟩,
  ⟨641, 513, 6, 10, 34⟩,
  ⟨641, 640, 6, 10, 34⟩,
  ⟨641, 641, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range639Keys : erdos1011PriceS10A5L9Range639Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range639Domain 639 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range639Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range639Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range639 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 642) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range639Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range639Keys erdos1011PriceS10A5L9Range639Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range639
