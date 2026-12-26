import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range763Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range763Table : List Erdos1011PriceWitness := [
  ⟨763, 1, 4, 2, 40⟩,
  ⟨763, 2, 4, 2, 40⟩,
  ⟨763, 8, 4, 2, 40⟩,
  ⟨763, 9, 4, 4, 64⟩,
  ⟨763, 10, 4, 4, 66⟩,
  ⟨763, 16, 4, 4, 40⟩,
  ⟨763, 17, 4, 4, 66⟩,
  ⟨763, 18, 4, 4, 66⟩,
  ⟨763, 32, 4, 4, 40⟩,
  ⟨763, 33, 4, 4, 66⟩,
  ⟨763, 34, 4, 4, 66⟩,
  ⟨763, 40, 4, 4, 66⟩,
  ⟨763, 41, 4, 6, 84⟩,
  ⟨763, 42, 4, 6, 86⟩,
  ⟨763, 64, 4, 4, 40⟩,
  ⟨763, 65, 4, 4, 66⟩,
  ⟨763, 66, 4, 4, 66⟩,
  ⟨763, 72, 4, 4, 66⟩,
  ⟨763, 73, 3, 6, 84⟩,
  ⟨763, 74, 4, 6, 86⟩,
  ⟨763, 80, 4, 6, 66⟩,
  ⟨763, 81, 3, 7, 83⟩,
  ⟨763, 82, 3, 7, 83⟩,
  ⟨763, 128, 4, 2, 40⟩,
  ⟨763, 129, 4, 4, 66⟩,
  ⟨763, 130, 4, 4, 64⟩,
  ⟨763, 136, 4, 4, 64⟩,
  ⟨763, 137, 4, 4, 84⟩,
  ⟨763, 138, 4, 4, 84⟩,
  ⟨763, 144, 4, 4, 66⟩,
  ⟨763, 145, 4, 6, 86⟩,
  ⟨763, 146, 3, 6, 84⟩,
  ⟨763, 160, 4, 4, 66⟩,
  ⟨763, 161, 4, 6, 86⟩,
  ⟨763, 162, 4, 6, 84⟩,
  ⟨763, 168, 4, 6, 84⟩,
  ⟨763, 169, 4, 6, 98⟩,
  ⟨763, 170, 4, 6, 98⟩,
  ⟨763, 512, 4, 4, 40⟩,
  ⟨763, 513, 4, 4, 66⟩,
  ⟨763, 514, 4, 4, 66⟩,
  ⟨763, 520, 4, 4, 66⟩,
  ⟨763, 521, 3, 6, 82⟩,
  ⟨763, 522, 3, 6, 86⟩,
  ⟨763, 528, 3, 6, 65⟩,
  ⟨763, 529, 3, 7, 81⟩,
  ⟨763, 530, 3, 7, 81⟩,
  ⟨763, 544, 3, 6, 66⟩,
  ⟨763, 545, 3, 6, 83⟩,
  ⟨763, 546, 3, 6, 83⟩,
  ⟨763, 552, 3, 6, 83⟩,
  ⟨763, 553, 3, 7, 94⟩,
  ⟨763, 554, 3, 8, 96⟩,
  ⟨763, 576, 3, 6, 65⟩,
  ⟨763, 577, 3, 7, 81⟩,
  ⟨763, 578, 3, 7, 81⟩,
  ⟨763, 584, 3, 7, 81⟩,
  ⟨763, 585, 2, 8, 92⟩,
  ⟨763, 586, 3, 8, 94⟩,
  ⟨763, 592, 3, 8, 80⟩,
  ⟨763, 593, 2, 8, 92⟩,
  ⟨763, 594, 2, 8, 92⟩,
  ⟨763, 640, 4, 4, 66⟩,
  ⟨763, 641, 3, 6, 86⟩,
  ⟨763, 642, 3, 6, 82⟩,
  ⟨763, 648, 3, 6, 82⟩,
  ⟨763, 649, 3, 7, 96⟩,
  ⟨763, 650, 3, 7, 96⟩,
  ⟨763, 656, 3, 7, 81⟩,
  ⟨763, 657, 3, 8, 94⟩,
  ⟨763, 658, 2, 8, 92⟩,
  ⟨763, 672, 3, 6, 83⟩,
  ⟨763, 673, 3, 8, 96⟩,
  ⟨763, 674, 3, 7, 94⟩,
  ⟨763, 680, 3, 7, 94⟩,
  ⟨763, 681, 3, 8, 102⟩,
  ⟨763, 682, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range763Keys : erdos1011PriceS10A5L9Range763Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range763Domain 763 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range763Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range763Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range763 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range763Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range763Keys erdos1011PriceS10A5L9Range763Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range763
