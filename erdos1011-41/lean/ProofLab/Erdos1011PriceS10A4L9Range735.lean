import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range735Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range735Table : List Erdos1011PriceWitness := [
  ⟨735, 1, 4, 2, 40⟩,
  ⟨735, 2, 4, 4, 40⟩,
  ⟨735, 4, 4, 4, 40⟩,
  ⟨735, 5, 4, 4, 66⟩,
  ⟨735, 8, 4, 4, 40⟩,
  ⟨735, 9, 4, 4, 66⟩,
  ⟨735, 10, 3, 6, 66⟩,
  ⟨735, 16, 4, 2, 40⟩,
  ⟨735, 17, 4, 4, 64⟩,
  ⟨735, 18, 4, 4, 66⟩,
  ⟨735, 20, 4, 4, 66⟩,
  ⟨735, 21, 4, 6, 84⟩,
  ⟨735, 64, 4, 2, 40⟩,
  ⟨735, 65, 4, 4, 64⟩,
  ⟨735, 66, 4, 4, 66⟩,
  ⟨735, 68, 4, 4, 66⟩,
  ⟨735, 69, 4, 6, 84⟩,
  ⟨735, 72, 4, 4, 66⟩,
  ⟨735, 73, 3, 6, 84⟩,
  ⟨735, 74, 3, 6, 82⟩,
  ⟨735, 80, 4, 4, 66⟩,
  ⟨735, 81, 4, 4, 84⟩,
  ⟨735, 82, 3, 6, 86⟩,
  ⟨735, 84, 4, 6, 86⟩,
  ⟨735, 85, 3, 6, 98⟩,
  ⟨735, 128, 4, 2, 40⟩,
  ⟨735, 129, 4, 4, 66⟩,
  ⟨735, 130, 4, 4, 66⟩,
  ⟨735, 132, 4, 4, 66⟩,
  ⟨735, 133, 4, 6, 86⟩,
  ⟨735, 136, 4, 4, 66⟩,
  ⟨735, 137, 3, 6, 86⟩,
  ⟨735, 138, 3, 6, 82⟩,
  ⟨735, 144, 4, 4, 64⟩,
  ⟨735, 145, 4, 4, 84⟩,
  ⟨735, 146, 3, 6, 84⟩,
  ⟨735, 148, 4, 6, 84⟩,
  ⟨735, 149, 3, 6, 98⟩,
  ⟨735, 512, 4, 4, 40⟩,
  ⟨735, 513, 4, 4, 66⟩,
  ⟨735, 514, 3, 6, 64⟩,
  ⟨735, 516, 3, 6, 66⟩,
  ⟨735, 517, 3, 6, 82⟩,
  ⟨735, 520, 3, 6, 64⟩,
  ⟨735, 521, 3, 6, 80⟩,
  ⟨735, 522, 3, 8, 78⟩,
  ⟨735, 528, 4, 4, 66⟩,
  ⟨735, 529, 3, 6, 82⟩,
  ⟨735, 530, 3, 6, 80⟩,
  ⟨735, 532, 3, 6, 82⟩,
  ⟨735, 533, 3, 6, 94⟩,
  ⟨735, 576, 4, 4, 66⟩,
  ⟨735, 577, 3, 6, 82⟩,
  ⟨735, 578, 3, 6, 80⟩,
  ⟨735, 580, 3, 6, 82⟩,
  ⟨735, 581, 3, 6, 94⟩,
  ⟨735, 584, 3, 6, 80⟩,
  ⟨735, 585, 2, 6, 92⟩,
  ⟨735, 586, 2, 8, 88⟩,
  ⟨735, 592, 3, 6, 84⟩,
  ⟨735, 593, 3, 6, 94⟩,
  ⟨735, 594, 3, 8, 92⟩,
  ⟨735, 596, 3, 8, 94⟩,
  ⟨735, 640, 4, 4, 66⟩,
  ⟨735, 641, 3, 6, 84⟩,
  ⟨735, 642, 3, 6, 80⟩,
  ⟨735, 644, 3, 6, 82⟩,
  ⟨735, 645, 3, 8, 94⟩,
  ⟨735, 648, 3, 6, 80⟩,
  ⟨735, 649, 3, 8, 92⟩,
  ⟨735, 650, 2, 8, 88⟩,
  ⟨735, 656, 3, 6, 82⟩,
  ⟨735, 657, 3, 6, 94⟩,
  ⟨735, 658, 2, 6, 92⟩,
  ⟨735, 660, 3, 6, 94⟩]

theorem erdos1011PriceS10A4L9Range735Keys : erdos1011PriceS10A4L9Range735Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range735Domain 735 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range735Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range735Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range735 {R J : Nat}
    (hR : 735 ≤ R ∧ R < 736) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range735Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range735Keys erdos1011PriceS10A4L9Range735Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range735
