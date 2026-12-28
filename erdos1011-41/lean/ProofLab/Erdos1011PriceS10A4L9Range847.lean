import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range847Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range847Table : List Erdos1011PriceWitness := [
  ⟨847, 1, 6, 6, 42⟩,
  ⟨847, 2, 6, 6, 42⟩,
  ⟨847, 4, 6, 6, 42⟩,
  ⟨847, 5, 4, 6, 66⟩,
  ⟨847, 8, 6, 4, 42⟩,
  ⟨847, 9, 4, 6, 66⟩,
  ⟨847, 10, 4, 6, 66⟩,
  ⟨847, 64, 6, 2, 40⟩,
  ⟨847, 65, 4, 6, 66⟩,
  ⟨847, 66, 4, 6, 66⟩,
  ⟨847, 68, 4, 6, 66⟩,
  ⟨847, 69, 4, 6, 82⟩,
  ⟨847, 72, 4, 4, 66⟩,
  ⟨847, 73, 4, 6, 80⟩,
  ⟨847, 74, 4, 6, 80⟩,
  ⟨847, 256, 6, 4, 40⟩,
  ⟨847, 258, 4, 6, 66⟩,
  ⟨847, 260, 4, 6, 66⟩,
  ⟨847, 264, 4, 4, 68⟩,
  ⟨847, 266, 4, 6, 82⟩,
  ⟨847, 320, 4, 4, 68⟩,
  ⟨847, 322, 4, 6, 82⟩,
  ⟨847, 324, 4, 6, 82⟩,
  ⟨847, 328, 4, 6, 82⟩,
  ⟨847, 330, 4, 6, 92⟩,
  ⟨847, 512, 6, 6, 42⟩,
  ⟨847, 513, 4, 6, 66⟩,
  ⟨847, 514, 4, 6, 66⟩,
  ⟨847, 516, 4, 6, 66⟩,
  ⟨847, 517, 4, 8, 78⟩,
  ⟨847, 520, 4, 6, 66⟩,
  ⟨847, 521, 4, 8, 80⟩,
  ⟨847, 522, 4, 8, 80⟩,
  ⟨847, 576, 4, 6, 66⟩,
  ⟨847, 577, 4, 6, 82⟩,
  ⟨847, 578, 4, 6, 82⟩,
  ⟨847, 580, 4, 6, 82⟩,
  ⟨847, 581, 3, 8, 86⟩,
  ⟨847, 584, 4, 6, 80⟩,
  ⟨847, 585, 3, 8, 88⟩,
  ⟨847, 586, 4, 8, 88⟩,
  ⟨847, 768, 4, 6, 66⟩,
  ⟨847, 770, 4, 8, 82⟩,
  ⟨847, 772, 4, 8, 82⟩,
  ⟨847, 776, 4, 6, 82⟩,
  ⟨847, 778, 4, 8, 88⟩,
  ⟨847, 832, 4, 6, 82⟩,
  ⟨847, 834, 4, 8, 90⟩,
  ⟨847, 836, 4, 8, 90⟩,
  ⟨847, 840, 4, 6, 92⟩,
  ⟨848, 16, 8, 6, 32⟩,
  ⟨848, 64, 8, 6, 30⟩,
  ⟨848, 80, 8, 6, 48⟩,
  ⟨848, 256, 8, 6, 32⟩,
  ⟨848, 272, 8, 6, 48⟩,
  ⟨848, 320, 8, 6, 48⟩,
  ⟨848, 336, 8, 8, 48⟩,
  ⟨848, 512, 6, 8, 30⟩,
  ⟨848, 528, 6, 8, 42⟩,
  ⟨848, 576, 6, 8, 44⟩,
  ⟨848, 592, 6, 8, 44⟩,
  ⟨848, 768, 6, 8, 42⟩,
  ⟨848, 784, 4, 8, 42⟩,
  ⟨848, 832, 6, 8, 44⟩,
  ⟨848, 848, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range847Keys : erdos1011PriceS10A4L9Range847Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range847Domain 847 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range847Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range847Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range847 {R J : Nat}
    (hR : 847 ≤ R ∧ R < 849) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range847Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range847Keys erdos1011PriceS10A4L9Range847Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range847
