import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range819Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range819Table : List Erdos1011PriceWitness := [
  ⟨819, 1, 8, 8, 48⟩,
  ⟨819, 2, 8, 6, 48⟩,
  ⟨819, 16, 8, 6, 48⟩,
  ⟨819, 18, 6, 8, 80⟩,
  ⟨819, 32, 8, 8, 48⟩,
  ⟨819, 33, 6, 8, 76⟩,
  ⟨819, 34, 6, 8, 78⟩,
  ⟨819, 48, 6, 8, 78⟩,
  ⟨819, 50, 6, 8, 90⟩,
  ⟨819, 256, 8, 8, 48⟩,
  ⟨819, 257, 6, 8, 76⟩,
  ⟨819, 258, 6, 8, 78⟩,
  ⟨819, 272, 6, 8, 78⟩,
  ⟨819, 274, 6, 8, 90⟩,
  ⟨819, 288, 6, 8, 76⟩,
  ⟨819, 289, 6, 8, 86⟩,
  ⟨819, 290, 6, 8, 88⟩,
  ⟨819, 304, 6, 8, 88⟩,
  ⟨819, 306, 6, 8, 88⟩,
  ⟨819, 512, 8, 8, 48⟩,
  ⟨819, 513, 6, 8, 76⟩,
  ⟨819, 514, 6, 8, 78⟩,
  ⟨819, 528, 6, 8, 78⟩,
  ⟨819, 530, 6, 8, 90⟩,
  ⟨819, 544, 6, 8, 76⟩,
  ⟨819, 545, 6, 8, 86⟩,
  ⟨819, 546, 6, 8, 88⟩,
  ⟨819, 560, 6, 8, 88⟩,
  ⟨819, 562, 6, 8, 88⟩,
  ⟨819, 768, 6, 8, 76⟩,
  ⟨819, 769, 6, 8, 86⟩,
  ⟨819, 770, 6, 8, 88⟩,
  ⟨819, 784, 6, 8, 88⟩,
  ⟨819, 786, 6, 8, 88⟩,
  ⟨819, 800, 6, 8, 86⟩,
  ⟨819, 801, 4, 8, 84⟩,
  ⟨819, 802, 6, 8, 86⟩,
  ⟨819, 816, 6, 8, 86⟩,
  ⟨820, 4, 8, 6, 40⟩,
  ⟨820, 16, 8, 6, 40⟩,
  ⟨820, 20, 8, 8, 64⟩,
  ⟨820, 32, 8, 8, 40⟩,
  ⟨820, 36, 8, 8, 64⟩,
  ⟨820, 48, 8, 8, 64⟩,
  ⟨820, 52, 8, 8, 72⟩,
  ⟨820, 256, 8, 8, 40⟩,
  ⟨820, 260, 8, 8, 64⟩,
  ⟨820, 272, 8, 8, 64⟩,
  ⟨820, 276, 8, 8, 72⟩,
  ⟨820, 288, 8, 8, 64⟩,
  ⟨820, 292, 8, 8, 72⟩,
  ⟨820, 304, 8, 8, 72⟩,
  ⟨820, 308, 8, 8, 64⟩,
  ⟨820, 512, 8, 8, 40⟩,
  ⟨820, 516, 8, 8, 64⟩,
  ⟨820, 528, 8, 8, 64⟩,
  ⟨820, 532, 8, 8, 72⟩,
  ⟨820, 544, 8, 8, 64⟩,
  ⟨820, 548, 8, 8, 72⟩,
  ⟨820, 560, 8, 8, 72⟩,
  ⟨820, 564, 8, 8, 64⟩,
  ⟨820, 768, 8, 8, 64⟩,
  ⟨820, 772, 8, 8, 72⟩,
  ⟨820, 784, 8, 8, 72⟩,
  ⟨820, 788, 8, 8, 64⟩,
  ⟨820, 800, 6, 8, 64⟩,
  ⟨820, 804, 4, 8, 58⟩,
  ⟨820, 816, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range819Keys : erdos1011PriceS10A4L5Range819Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range819Domain 819 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range819Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range819Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range819 {R J : Nat}
    (hR : 819 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range819Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range819Keys erdos1011PriceS10A4L5Range819Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range819
