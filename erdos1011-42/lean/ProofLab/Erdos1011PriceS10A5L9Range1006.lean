import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1006Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1006Table : List Erdos1011PriceWitness := [
  ⟨1006, 2, 4, 2, 40⟩,
  ⟨1006, 4, 4, 4, 40⟩,
  ⟨1006, 8, 4, 2, 40⟩,
  ⟨1006, 10, 4, 4, 64⟩,
  ⟨1006, 32, 4, 2, 40⟩,
  ⟨1006, 34, 4, 4, 64⟩,
  ⟨1006, 36, 4, 4, 66⟩,
  ⟨1006, 40, 4, 4, 66⟩,
  ⟨1006, 42, 4, 4, 84⟩,
  ⟨1006, 64, 4, 4, 40⟩,
  ⟨1006, 66, 4, 4, 66⟩,
  ⟨1006, 68, 4, 6, 66⟩,
  ⟨1006, 72, 4, 4, 66⟩,
  ⟨1006, 74, 4, 6, 84⟩,
  ⟨1006, 128, 4, 4, 40⟩,
  ⟨1006, 130, 4, 4, 66⟩,
  ⟨1006, 132, 4, 6, 66⟩,
  ⟨1006, 136, 4, 4, 66⟩,
  ⟨1006, 138, 4, 6, 84⟩,
  ⟨1006, 160, 4, 4, 66⟩,
  ⟨1006, 162, 4, 6, 84⟩,
  ⟨1006, 164, 3, 7, 83⟩,
  ⟨1006, 168, 4, 6, 86⟩,
  ⟨1006, 170, 4, 6, 98⟩,
  ⟨1006, 256, 4, 2, 40⟩,
  ⟨1006, 258, 4, 4, 66⟩,
  ⟨1006, 260, 4, 4, 66⟩,
  ⟨1006, 264, 4, 4, 64⟩,
  ⟨1006, 266, 4, 4, 84⟩,
  ⟨1006, 288, 4, 4, 64⟩,
  ⟨1006, 290, 4, 4, 84⟩,
  ⟨1006, 292, 3, 6, 84⟩,
  ⟨1006, 296, 4, 4, 84⟩,
  ⟨1006, 298, 4, 6, 98⟩,
  ⟨1006, 320, 4, 4, 66⟩,
  ⟨1006, 322, 4, 6, 86⟩,
  ⟨1006, 324, 3, 7, 83⟩,
  ⟨1006, 328, 4, 6, 84⟩,
  ⟨1006, 330, 4, 6, 98⟩,
  ⟨1006, 512, 4, 4, 40⟩,
  ⟨1006, 514, 4, 4, 66⟩,
  ⟨1006, 516, 3, 7, 65⟩,
  ⟨1006, 520, 4, 4, 66⟩,
  ⟨1006, 522, 3, 6, 84⟩,
  ⟨1006, 544, 4, 4, 66⟩,
  ⟨1006, 546, 3, 6, 84⟩,
  ⟨1006, 548, 3, 7, 81⟩,
  ⟨1006, 552, 4, 6, 86⟩,
  ⟨1006, 554, 3, 7, 98⟩,
  ⟨1006, 576, 4, 6, 66⟩,
  ⟨1006, 578, 3, 7, 83⟩,
  ⟨1006, 580, 3, 8, 80⟩,
  ⟨1006, 584, 3, 6, 83⟩,
  ⟨1006, 586, 3, 7, 94⟩,
  ⟨1006, 640, 4, 6, 66⟩,
  ⟨1006, 642, 3, 6, 83⟩,
  ⟨1006, 644, 3, 8, 80⟩,
  ⟨1006, 648, 3, 7, 83⟩,
  ⟨1006, 650, 3, 7, 94⟩,
  ⟨1006, 672, 3, 7, 83⟩,
  ⟨1006, 674, 3, 7, 94⟩,
  ⟨1006, 676, 2, 8, 92⟩,
  ⟨1006, 680, 3, 8, 96⟩,
  ⟨1006, 682, 3, 8, 102⟩,
  ⟨1006, 768, 4, 4, 66⟩,
  ⟨1006, 770, 4, 6, 86⟩,
  ⟨1006, 772, 3, 7, 81⟩,
  ⟨1006, 776, 3, 6, 84⟩,
  ⟨1006, 778, 3, 7, 98⟩,
  ⟨1006, 800, 3, 6, 84⟩,
  ⟨1006, 802, 3, 6, 98⟩,
  ⟨1006, 804, 2, 8, 92⟩,
  ⟨1006, 808, 3, 6, 98⟩,
  ⟨1006, 810, 3, 8, 106⟩,
  ⟨1006, 832, 3, 7, 83⟩,
  ⟨1006, 834, 3, 8, 96⟩,
  ⟨1006, 836, 2, 8, 92⟩,
  ⟨1006, 840, 3, 7, 94⟩,
  ⟨1006, 842, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range1006Keys : erdos1011PriceS10A5L9Range1006Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1006Domain 1006 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1006Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1006Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1006 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1006Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1006Keys erdos1011PriceS10A5L9Range1006Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1006
