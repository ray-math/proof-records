import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range847Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range847Table : List Erdos1011PriceWitness := [
  ⟨847, 1, 6, 6, 42⟩,
  ⟨847, 2, 6, 6, 42⟩,
  ⟨847, 4, 6, 6, 42⟩,
  ⟨847, 5, 4, 6, 72⟩,
  ⟨847, 8, 6, 4, 42⟩,
  ⟨847, 9, 4, 6, 72⟩,
  ⟨847, 10, 4, 6, 72⟩,
  ⟨847, 64, 6, 4, 42⟩,
  ⟨847, 66, 4, 6, 72⟩,
  ⟨847, 68, 4, 6, 72⟩,
  ⟨847, 72, 4, 6, 72⟩,
  ⟨847, 74, 4, 6, 88⟩,
  ⟨847, 256, 6, 6, 42⟩,
  ⟨847, 257, 4, 6, 72⟩,
  ⟨847, 258, 4, 6, 72⟩,
  ⟨847, 260, 4, 6, 72⟩,
  ⟨847, 261, 4, 8, 84⟩,
  ⟨847, 264, 4, 6, 72⟩,
  ⟨847, 265, 4, 8, 86⟩,
  ⟨847, 266, 4, 8, 86⟩,
  ⟨847, 320, 4, 6, 72⟩,
  ⟨847, 322, 4, 8, 86⟩,
  ⟨847, 324, 4, 8, 86⟩,
  ⟨847, 328, 4, 6, 88⟩,
  ⟨847, 330, 4, 8, 92⟩,
  ⟨847, 512, 6, 6, 42⟩,
  ⟨847, 513, 4, 6, 72⟩,
  ⟨847, 514, 4, 6, 72⟩,
  ⟨847, 516, 4, 6, 72⟩,
  ⟨847, 517, 4, 8, 84⟩,
  ⟨847, 520, 4, 6, 72⟩,
  ⟨847, 521, 4, 8, 86⟩,
  ⟨847, 522, 4, 8, 86⟩,
  ⟨847, 576, 4, 6, 72⟩,
  ⟨847, 578, 4, 8, 86⟩,
  ⟨847, 580, 4, 8, 86⟩,
  ⟨847, 584, 4, 6, 88⟩,
  ⟨847, 586, 4, 8, 92⟩,
  ⟨847, 768, 4, 6, 72⟩,
  ⟨847, 769, 4, 8, 84⟩,
  ⟨847, 770, 4, 8, 84⟩,
  ⟨847, 772, 4, 8, 84⟩,
  ⟨847, 773, 4, 8, 88⟩,
  ⟨847, 776, 4, 8, 86⟩,
  ⟨847, 777, 4, 8, 90⟩,
  ⟨847, 778, 4, 8, 90⟩,
  ⟨847, 832, 4, 8, 86⟩,
  ⟨847, 834, 4, 8, 90⟩,
  ⟨847, 836, 4, 8, 90⟩,
  ⟨847, 840, 4, 8, 92⟩,
  ⟨848, 16, 8, 6, 32⟩,
  ⟨848, 64, 8, 6, 32⟩,
  ⟨848, 80, 8, 8, 48⟩,
  ⟨848, 256, 8, 8, 32⟩,
  ⟨848, 272, 8, 8, 48⟩,
  ⟨848, 320, 8, 8, 48⟩,
  ⟨848, 336, 8, 8, 48⟩,
  ⟨848, 512, 8, 8, 32⟩,
  ⟨848, 528, 8, 8, 48⟩,
  ⟨848, 576, 8, 8, 48⟩,
  ⟨848, 592, 8, 8, 48⟩,
  ⟨848, 768, 6, 8, 44⟩,
  ⟨848, 784, 6, 8, 44⟩,
  ⟨848, 832, 6, 8, 44⟩,
  ⟨848, 848, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range847Keys : erdos1011PriceS10A4L7Range847Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range847Domain 847 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range847Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range847Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range847 {R J : Nat}
    (hR : 847 ≤ R ∧ R < 849) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range847Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range847Keys erdos1011PriceS10A4L7Range847Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range847
