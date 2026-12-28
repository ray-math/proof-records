import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range891Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range891Table : List Erdos1011PriceWitness := [
  ⟨891, 1, 4, 4, 40⟩,
  ⟨891, 2, 4, 2, 40⟩,
  ⟨891, 8, 4, 2, 40⟩,
  ⟨891, 9, 4, 4, 66⟩,
  ⟨891, 10, 4, 4, 66⟩,
  ⟨891, 16, 4, 4, 40⟩,
  ⟨891, 17, 3, 6, 66⟩,
  ⟨891, 18, 4, 4, 66⟩,
  ⟨891, 32, 4, 4, 40⟩,
  ⟨891, 33, 3, 6, 66⟩,
  ⟨891, 34, 4, 4, 66⟩,
  ⟨891, 40, 4, 4, 66⟩,
  ⟨891, 41, 3, 6, 82⟩,
  ⟨891, 42, 4, 6, 86⟩,
  ⟨891, 64, 4, 2, 40⟩,
  ⟨891, 65, 4, 4, 66⟩,
  ⟨891, 66, 4, 4, 64⟩,
  ⟨891, 72, 4, 4, 64⟩,
  ⟨891, 73, 3, 6, 84⟩,
  ⟨891, 74, 4, 4, 84⟩,
  ⟨891, 80, 4, 4, 66⟩,
  ⟨891, 81, 3, 6, 82⟩,
  ⟨891, 82, 4, 6, 84⟩,
  ⟨891, 256, 4, 2, 40⟩,
  ⟨891, 258, 4, 4, 64⟩,
  ⟨891, 264, 4, 4, 64⟩,
  ⟨891, 266, 4, 4, 84⟩,
  ⟨891, 272, 4, 4, 66⟩,
  ⟨891, 274, 4, 6, 84⟩,
  ⟨891, 288, 4, 4, 66⟩,
  ⟨891, 290, 4, 6, 84⟩,
  ⟨891, 296, 4, 6, 84⟩,
  ⟨891, 298, 3, 6, 98⟩,
  ⟨891, 320, 4, 4, 66⟩,
  ⟨891, 322, 4, 4, 84⟩,
  ⟨891, 328, 4, 4, 84⟩,
  ⟨891, 330, 4, 6, 98⟩,
  ⟨891, 336, 4, 6, 86⟩,
  ⟨891, 338, 3, 6, 98⟩,
  ⟨891, 512, 4, 4, 40⟩,
  ⟨891, 513, 3, 6, 64⟩,
  ⟨891, 514, 4, 4, 66⟩,
  ⟨891, 520, 4, 4, 66⟩,
  ⟨891, 521, 3, 6, 80⟩,
  ⟨891, 522, 3, 6, 86⟩,
  ⟨891, 528, 3, 6, 66⟩,
  ⟨891, 529, 3, 8, 78⟩,
  ⟨891, 530, 3, 6, 82⟩,
  ⟨891, 544, 3, 6, 66⟩,
  ⟨891, 545, 3, 8, 78⟩,
  ⟨891, 546, 3, 6, 82⟩,
  ⟨891, 552, 3, 6, 82⟩,
  ⟨891, 553, 2, 8, 88⟩,
  ⟨891, 554, 3, 8, 94⟩,
  ⟨891, 576, 4, 4, 66⟩,
  ⟨891, 577, 3, 6, 80⟩,
  ⟨891, 578, 3, 6, 84⟩,
  ⟨891, 584, 3, 6, 84⟩,
  ⟨891, 585, 2, 6, 92⟩,
  ⟨891, 586, 3, 6, 96⟩,
  ⟨891, 592, 3, 6, 82⟩,
  ⟨891, 593, 2, 8, 88⟩,
  ⟨891, 594, 3, 6, 94⟩,
  ⟨891, 768, 4, 4, 66⟩,
  ⟨891, 770, 3, 6, 84⟩,
  ⟨891, 776, 3, 6, 84⟩,
  ⟨891, 778, 3, 6, 96⟩,
  ⟨891, 784, 3, 6, 82⟩,
  ⟨891, 786, 3, 6, 94⟩,
  ⟨891, 800, 3, 6, 82⟩,
  ⟨891, 802, 3, 6, 94⟩,
  ⟨891, 808, 3, 6, 94⟩,
  ⟨891, 832, 3, 6, 86⟩,
  ⟨891, 834, 3, 6, 96⟩,
  ⟨891, 840, 3, 6, 96⟩,
  ⟨891, 848, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L9Range891Keys : erdos1011PriceS10A4L9Range891Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range891Domain 891 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range891Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range891Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range891 {R J : Nat}
    (hR : 891 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range891Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range891Keys erdos1011PriceS10A4L9Range891Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range891
