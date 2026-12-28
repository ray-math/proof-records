import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range879Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range879Table : List Erdos1011PriceWitness := [
  ⟨879, 1, 4, 4, 40⟩,
  ⟨879, 2, 4, 4, 40⟩,
  ⟨879, 4, 4, 4, 40⟩,
  ⟨879, 5, 4, 6, 66⟩,
  ⟨879, 8, 4, 2, 40⟩,
  ⟨879, 9, 4, 4, 66⟩,
  ⟨879, 10, 4, 4, 66⟩,
  ⟨879, 32, 4, 2, 40⟩,
  ⟨879, 33, 4, 4, 66⟩,
  ⟨879, 34, 4, 4, 66⟩,
  ⟨879, 36, 4, 4, 66⟩,
  ⟨879, 37, 3, 7, 83⟩,
  ⟨879, 40, 4, 4, 66⟩,
  ⟨879, 41, 4, 6, 86⟩,
  ⟨879, 42, 4, 6, 86⟩,
  ⟨879, 64, 4, 2, 40⟩,
  ⟨879, 65, 4, 4, 66⟩,
  ⟨879, 66, 4, 4, 66⟩,
  ⟨879, 68, 4, 4, 66⟩,
  ⟨879, 69, 3, 7, 83⟩,
  ⟨879, 72, 4, 4, 64⟩,
  ⟨879, 73, 3, 6, 84⟩,
  ⟨879, 74, 4, 6, 84⟩,
  ⟨879, 256, 4, 2, 40⟩,
  ⟨879, 258, 4, 4, 66⟩,
  ⟨879, 260, 4, 4, 66⟩,
  ⟨879, 264, 4, 4, 64⟩,
  ⟨879, 266, 4, 6, 84⟩,
  ⟨879, 288, 4, 4, 64⟩,
  ⟨879, 290, 4, 6, 84⟩,
  ⟨879, 292, 3, 6, 84⟩,
  ⟨879, 296, 4, 4, 84⟩,
  ⟨879, 298, 4, 6, 98⟩,
  ⟨879, 320, 4, 4, 66⟩,
  ⟨879, 322, 4, 6, 86⟩,
  ⟨879, 324, 4, 6, 86⟩,
  ⟨879, 328, 4, 4, 84⟩,
  ⟨879, 330, 4, 6, 98⟩,
  ⟨879, 512, 4, 4, 40⟩,
  ⟨879, 513, 3, 6, 65⟩,
  ⟨879, 514, 3, 6, 66⟩,
  ⟨879, 516, 3, 6, 65⟩,
  ⟨879, 517, 3, 8, 80⟩,
  ⟨879, 520, 4, 4, 66⟩,
  ⟨879, 521, 3, 7, 81⟩,
  ⟨879, 522, 3, 6, 83⟩,
  ⟨879, 544, 4, 4, 66⟩,
  ⟨879, 545, 3, 7, 81⟩,
  ⟨879, 546, 3, 6, 83⟩,
  ⟨879, 548, 3, 7, 81⟩,
  ⟨879, 549, 2, 8, 92⟩,
  ⟨879, 552, 3, 6, 86⟩,
  ⟨879, 553, 3, 8, 94⟩,
  ⟨879, 554, 3, 8, 96⟩,
  ⟨879, 576, 4, 4, 66⟩,
  ⟨879, 577, 3, 7, 81⟩,
  ⟨879, 578, 3, 6, 83⟩,
  ⟨879, 580, 3, 7, 81⟩,
  ⟨879, 581, 2, 8, 92⟩,
  ⟨879, 584, 3, 6, 82⟩,
  ⟨879, 585, 2, 8, 92⟩,
  ⟨879, 586, 3, 7, 94⟩,
  ⟨879, 768, 4, 4, 66⟩,
  ⟨879, 770, 3, 6, 83⟩,
  ⟨879, 772, 3, 7, 81⟩,
  ⟨879, 776, 3, 6, 82⟩,
  ⟨879, 778, 3, 7, 94⟩,
  ⟨879, 800, 3, 6, 82⟩,
  ⟨879, 802, 3, 7, 94⟩,
  ⟨879, 804, 2, 8, 92⟩,
  ⟨879, 808, 3, 7, 96⟩,
  ⟨879, 810, 3, 8, 102⟩,
  ⟨879, 832, 3, 6, 86⟩,
  ⟨879, 834, 3, 8, 96⟩,
  ⟨879, 836, 3, 8, 94⟩,
  ⟨879, 840, 3, 7, 96⟩,
  ⟨879, 842, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range879Keys : erdos1011PriceS10A5L9Range879Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range879Domain 879 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range879Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range879Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range879 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range879Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range879Keys erdos1011PriceS10A5L9Range879Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range879
