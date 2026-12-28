import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range819Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range819Table : List Erdos1011PriceWitness := [
  ⟨819, 1, 8, 6, 46⟩,
  ⟨819, 2, 6, 6, 48⟩,
  ⟨819, 16, 6, 6, 48⟩,
  ⟨819, 17, 6, 6, 74⟩,
  ⟨819, 18, 6, 8, 72⟩,
  ⟨819, 32, 8, 6, 46⟩,
  ⟨819, 33, 6, 6, 76⟩,
  ⟨819, 34, 6, 6, 74⟩,
  ⟨819, 256, 6, 8, 46⟩,
  ⟨819, 257, 6, 8, 72⟩,
  ⟨819, 258, 6, 8, 70⟩,
  ⟨819, 272, 6, 8, 70⟩,
  ⟨819, 273, 6, 8, 84⟩,
  ⟨819, 274, 6, 8, 82⟩,
  ⟨819, 288, 6, 8, 72⟩,
  ⟨819, 289, 6, 8, 86⟩,
  ⟨819, 290, 6, 8, 84⟩,
  ⟨819, 512, 6, 8, 46⟩,
  ⟨819, 513, 6, 8, 72⟩,
  ⟨819, 514, 6, 8, 70⟩,
  ⟨819, 528, 6, 8, 70⟩,
  ⟨819, 529, 6, 8, 84⟩,
  ⟨819, 530, 6, 8, 82⟩,
  ⟨819, 544, 6, 8, 72⟩,
  ⟨819, 545, 6, 8, 86⟩,
  ⟨819, 546, 6, 8, 84⟩,
  ⟨819, 768, 6, 8, 68⟩,
  ⟨819, 769, 6, 8, 82⟩,
  ⟨819, 770, 4, 8, 78⟩,
  ⟨819, 784, 4, 8, 78⟩,
  ⟨819, 785, 4, 8, 78⟩,
  ⟨819, 786, 4, 8, 72⟩,
  ⟨819, 800, 6, 8, 82⟩,
  ⟨819, 801, 4, 8, 84⟩,
  ⟨819, 802, 4, 8, 78⟩,
  ⟨820, 4, 8, 6, 38⟩,
  ⟨820, 16, 8, 6, 40⟩,
  ⟨820, 20, 8, 8, 64⟩,
  ⟨820, 32, 8, 8, 40⟩,
  ⟨820, 36, 8, 8, 64⟩,
  ⟨820, 256, 8, 8, 40⟩,
  ⟨820, 260, 8, 8, 64⟩,
  ⟨820, 272, 8, 8, 64⟩,
  ⟨820, 276, 8, 8, 72⟩,
  ⟨820, 288, 6, 8, 64⟩,
  ⟨820, 292, 6, 8, 72⟩,
  ⟨820, 512, 8, 8, 40⟩,
  ⟨820, 516, 8, 8, 64⟩,
  ⟨820, 528, 8, 8, 64⟩,
  ⟨820, 532, 8, 8, 72⟩,
  ⟨820, 544, 6, 8, 64⟩,
  ⟨820, 548, 6, 8, 72⟩,
  ⟨820, 768, 6, 8, 58⟩,
  ⟨820, 772, 6, 8, 66⟩,
  ⟨820, 784, 6, 8, 64⟩,
  ⟨820, 788, 6, 8, 60⟩,
  ⟨820, 800, 6, 8, 62⟩,
  ⟨820, 804, 6, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range819Keys : erdos1011PriceS10A4L7Range819Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range819Domain 819 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range819Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range819Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range819 {R J : Nat}
    (hR : 819 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range819Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range819Keys erdos1011PriceS10A4L7Range819Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range819
