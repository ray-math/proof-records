import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range990Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range990Table : List Erdos1011PriceWitness := [
  ⟨990, 2, 4, 2, 40⟩,
  ⟨990, 4, 4, 4, 40⟩,
  ⟨990, 8, 4, 4, 40⟩,
  ⟨990, 10, 4, 4, 66⟩,
  ⟨990, 16, 4, 2, 40⟩,
  ⟨990, 18, 4, 4, 64⟩,
  ⟨990, 20, 4, 4, 66⟩,
  ⟨990, 64, 4, 2, 40⟩,
  ⟨990, 66, 4, 4, 64⟩,
  ⟨990, 68, 4, 4, 66⟩,
  ⟨990, 72, 4, 4, 66⟩,
  ⟨990, 74, 4, 6, 84⟩,
  ⟨990, 80, 4, 4, 66⟩,
  ⟨990, 82, 4, 4, 84⟩,
  ⟨990, 84, 4, 6, 86⟩,
  ⟨990, 128, 4, 4, 40⟩,
  ⟨990, 130, 4, 4, 66⟩,
  ⟨990, 132, 4, 6, 66⟩,
  ⟨990, 136, 4, 6, 66⟩,
  ⟨990, 138, 3, 7, 83⟩,
  ⟨990, 144, 4, 4, 66⟩,
  ⟨990, 146, 3, 6, 84⟩,
  ⟨990, 148, 3, 7, 83⟩,
  ⟨990, 256, 4, 2, 40⟩,
  ⟨990, 258, 4, 4, 66⟩,
  ⟨990, 260, 4, 4, 66⟩,
  ⟨990, 264, 4, 4, 66⟩,
  ⟨990, 266, 4, 6, 86⟩,
  ⟨990, 272, 4, 4, 64⟩,
  ⟨990, 274, 4, 4, 84⟩,
  ⟨990, 276, 4, 6, 84⟩,
  ⟨990, 320, 4, 4, 64⟩,
  ⟨990, 322, 4, 4, 84⟩,
  ⟨990, 324, 4, 6, 84⟩,
  ⟨990, 328, 4, 6, 84⟩,
  ⟨990, 330, 4, 6, 98⟩,
  ⟨990, 336, 4, 4, 84⟩,
  ⟨990, 338, 4, 6, 98⟩,
  ⟨990, 340, 4, 6, 98⟩,
  ⟨990, 512, 4, 4, 40⟩,
  ⟨990, 514, 4, 4, 66⟩,
  ⟨990, 516, 4, 6, 66⟩,
  ⟨990, 520, 4, 6, 66⟩,
  ⟨990, 522, 3, 7, 83⟩,
  ⟨990, 528, 4, 4, 66⟩,
  ⟨990, 530, 3, 6, 84⟩,
  ⟨990, 532, 3, 7, 83⟩,
  ⟨990, 576, 4, 4, 66⟩,
  ⟨990, 578, 3, 6, 84⟩,
  ⟨990, 580, 3, 7, 83⟩,
  ⟨990, 584, 3, 6, 83⟩,
  ⟨990, 586, 3, 7, 94⟩,
  ⟨990, 592, 4, 6, 86⟩,
  ⟨990, 594, 3, 6, 98⟩,
  ⟨990, 596, 3, 8, 96⟩,
  ⟨990, 640, 3, 7, 65⟩,
  ⟨990, 642, 3, 7, 81⟩,
  ⟨990, 644, 3, 8, 80⟩,
  ⟨990, 648, 3, 8, 80⟩,
  ⟨990, 650, 2, 8, 92⟩,
  ⟨990, 656, 3, 7, 81⟩,
  ⟨990, 658, 2, 8, 92⟩,
  ⟨990, 660, 2, 8, 92⟩,
  ⟨990, 768, 4, 4, 66⟩,
  ⟨990, 770, 4, 6, 86⟩,
  ⟨990, 772, 3, 6, 83⟩,
  ⟨990, 776, 3, 7, 83⟩,
  ⟨990, 778, 3, 8, 96⟩,
  ⟨990, 784, 3, 6, 84⟩,
  ⟨990, 786, 3, 6, 98⟩,
  ⟨990, 788, 3, 7, 94⟩,
  ⟨990, 832, 3, 6, 84⟩,
  ⟨990, 834, 3, 7, 98⟩,
  ⟨990, 836, 3, 7, 94⟩,
  ⟨990, 840, 3, 7, 94⟩,
  ⟨990, 842, 3, 8, 102⟩,
  ⟨990, 848, 3, 7, 98⟩,
  ⟨990, 850, 3, 8, 106⟩,
  ⟨990, 852, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range990Keys : erdos1011PriceS10A5L9Range990Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range990Domain 990 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range990Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range990Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range990 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range990Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range990Keys erdos1011PriceS10A5L9Range990Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range990
