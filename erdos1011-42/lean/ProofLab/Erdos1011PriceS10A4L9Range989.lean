import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range989Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range989Table : List Erdos1011PriceWitness := [
  ⟨989, 1, 4, 2, 40⟩,
  ⟨989, 4, 4, 2, 40⟩,
  ⟨989, 5, 4, 4, 66⟩,
  ⟨989, 8, 4, 4, 40⟩,
  ⟨989, 9, 4, 4, 66⟩,
  ⟨989, 16, 4, 2, 40⟩,
  ⟨989, 17, 4, 4, 64⟩,
  ⟨989, 20, 4, 4, 64⟩,
  ⟨989, 21, 4, 4, 84⟩,
  ⟨989, 64, 4, 2, 40⟩,
  ⟨989, 65, 4, 4, 64⟩,
  ⟨989, 68, 4, 4, 64⟩,
  ⟨989, 69, 4, 4, 84⟩,
  ⟨989, 72, 4, 4, 66⟩,
  ⟨989, 73, 3, 6, 84⟩,
  ⟨989, 80, 4, 4, 66⟩,
  ⟨989, 81, 4, 4, 84⟩,
  ⟨989, 84, 4, 4, 84⟩,
  ⟨989, 85, 4, 6, 98⟩,
  ⟨989, 128, 4, 4, 40⟩,
  ⟨989, 129, 4, 4, 66⟩,
  ⟨989, 132, 4, 4, 66⟩,
  ⟨989, 133, 4, 6, 86⟩,
  ⟨989, 136, 3, 6, 66⟩,
  ⟨989, 137, 3, 6, 82⟩,
  ⟨989, 144, 4, 4, 66⟩,
  ⟨989, 145, 4, 6, 84⟩,
  ⟨989, 148, 4, 6, 84⟩,
  ⟨989, 149, 3, 6, 98⟩,
  ⟨989, 256, 4, 4, 40⟩,
  ⟨989, 260, 4, 4, 66⟩,
  ⟨989, 264, 3, 6, 66⟩,
  ⟨989, 272, 4, 4, 66⟩,
  ⟨989, 276, 4, 6, 84⟩,
  ⟨989, 320, 4, 4, 66⟩,
  ⟨989, 324, 4, 6, 84⟩,
  ⟨989, 328, 3, 6, 82⟩,
  ⟨989, 336, 4, 6, 86⟩,
  ⟨989, 340, 3, 6, 98⟩,
  ⟨989, 512, 4, 4, 40⟩,
  ⟨989, 513, 4, 4, 66⟩,
  ⟨989, 516, 4, 4, 66⟩,
  ⟨989, 517, 3, 6, 86⟩,
  ⟨989, 520, 3, 6, 64⟩,
  ⟨989, 521, 3, 6, 80⟩,
  ⟨989, 528, 4, 4, 66⟩,
  ⟨989, 529, 3, 6, 84⟩,
  ⟨989, 532, 3, 6, 84⟩,
  ⟨989, 533, 3, 6, 96⟩,
  ⟨989, 576, 4, 4, 66⟩,
  ⟨989, 577, 3, 6, 84⟩,
  ⟨989, 580, 3, 6, 84⟩,
  ⟨989, 581, 3, 6, 96⟩,
  ⟨989, 584, 3, 6, 80⟩,
  ⟨989, 585, 2, 6, 92⟩,
  ⟨989, 592, 3, 6, 86⟩,
  ⟨989, 593, 3, 6, 96⟩,
  ⟨989, 596, 3, 6, 96⟩,
  ⟨989, 640, 3, 6, 66⟩,
  ⟨989, 641, 3, 6, 82⟩,
  ⟨989, 644, 3, 6, 82⟩,
  ⟨989, 645, 3, 8, 94⟩,
  ⟨989, 648, 3, 8, 78⟩,
  ⟨989, 649, 2, 8, 88⟩,
  ⟨989, 656, 3, 6, 82⟩,
  ⟨989, 657, 3, 6, 94⟩,
  ⟨989, 660, 3, 6, 94⟩,
  ⟨989, 768, 3, 6, 66⟩,
  ⟨989, 772, 3, 6, 82⟩,
  ⟨989, 776, 3, 8, 78⟩,
  ⟨989, 784, 3, 6, 82⟩,
  ⟨989, 788, 3, 6, 94⟩,
  ⟨989, 832, 3, 6, 82⟩,
  ⟨989, 836, 3, 6, 94⟩,
  ⟨989, 840, 2, 8, 88⟩,
  ⟨989, 848, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L9Range989Keys : erdos1011PriceS10A4L9Range989Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range989Domain 989 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range989Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range989Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range989 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range989Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range989Keys erdos1011PriceS10A4L9Range989Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range989
