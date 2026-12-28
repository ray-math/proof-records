import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range821Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range821Table : List Erdos1011PriceWitness := [
  ⟨821, 1, 8, 4, 46⟩,
  ⟨821, 4, 8, 4, 46⟩,
  ⟨821, 5, 8, 6, 76⟩,
  ⟨821, 16, 8, 6, 48⟩,
  ⟨821, 17, 8, 6, 78⟩,
  ⟨821, 20, 8, 6, 80⟩,
  ⟨821, 21, 6, 6, 96⟩,
  ⟨821, 32, 8, 6, 48⟩,
  ⟨821, 33, 8, 6, 80⟩,
  ⟨821, 36, 8, 6, 78⟩,
  ⟨821, 37, 6, 6, 96⟩,
  ⟨821, 256, 8, 8, 48⟩,
  ⟨821, 257, 6, 8, 76⟩,
  ⟨821, 260, 6, 8, 76⟩,
  ⟨821, 261, 6, 8, 90⟩,
  ⟨821, 272, 6, 8, 74⟩,
  ⟨821, 273, 6, 8, 88⟩,
  ⟨821, 276, 6, 8, 88⟩,
  ⟨821, 277, 6, 8, 90⟩,
  ⟨821, 288, 6, 8, 74⟩,
  ⟨821, 289, 6, 8, 88⟩,
  ⟨821, 292, 6, 8, 88⟩,
  ⟨821, 293, 6, 8, 90⟩,
  ⟨821, 512, 8, 8, 48⟩,
  ⟨821, 513, 6, 8, 76⟩,
  ⟨821, 516, 6, 8, 76⟩,
  ⟨821, 517, 6, 8, 90⟩,
  ⟨821, 528, 6, 8, 74⟩,
  ⟨821, 529, 6, 8, 88⟩,
  ⟨821, 532, 6, 8, 88⟩,
  ⟨821, 533, 6, 8, 90⟩,
  ⟨821, 544, 6, 8, 74⟩,
  ⟨821, 545, 6, 8, 88⟩,
  ⟨821, 548, 6, 8, 88⟩,
  ⟨821, 549, 6, 8, 90⟩,
  ⟨821, 768, 6, 8, 68⟩,
  ⟨821, 769, 4, 8, 82⟩,
  ⟨821, 772, 4, 8, 82⟩,
  ⟨821, 773, 4, 8, 84⟩,
  ⟨821, 784, 4, 8, 74⟩,
  ⟨821, 785, 4, 8, 76⟩,
  ⟨821, 788, 4, 8, 76⟩,
  ⟨821, 800, 4, 8, 74⟩,
  ⟨821, 801, 4, 8, 76⟩,
  ⟨821, 804, 4, 8, 76⟩,
  ⟨822, 2, 6, 6, 48⟩,
  ⟨822, 4, 8, 6, 46⟩,
  ⟨822, 16, 8, 6, 46⟩,
  ⟨822, 18, 6, 6, 74⟩,
  ⟨822, 20, 6, 6, 76⟩,
  ⟨822, 32, 6, 6, 48⟩,
  ⟨822, 34, 6, 8, 72⟩,
  ⟨822, 36, 6, 6, 74⟩,
  ⟨822, 256, 6, 8, 46⟩,
  ⟨822, 258, 6, 8, 70⟩,
  ⟨822, 260, 6, 8, 72⟩,
  ⟨822, 272, 6, 8, 72⟩,
  ⟨822, 274, 6, 8, 84⟩,
  ⟨822, 276, 6, 8, 86⟩,
  ⟨822, 288, 6, 8, 70⟩,
  ⟨822, 290, 6, 8, 82⟩,
  ⟨822, 292, 6, 8, 84⟩,
  ⟨822, 512, 6, 8, 46⟩,
  ⟨822, 514, 6, 8, 70⟩,
  ⟨822, 516, 6, 8, 72⟩,
  ⟨822, 528, 6, 8, 72⟩,
  ⟨822, 530, 6, 8, 84⟩,
  ⟨822, 532, 6, 8, 86⟩,
  ⟨822, 544, 6, 8, 70⟩,
  ⟨822, 546, 6, 8, 82⟩,
  ⟨822, 548, 6, 8, 84⟩,
  ⟨822, 768, 6, 8, 68⟩,
  ⟨822, 770, 4, 8, 78⟩,
  ⟨822, 772, 6, 8, 82⟩,
  ⟨822, 784, 6, 8, 82⟩,
  ⟨822, 786, 4, 8, 78⟩,
  ⟨822, 788, 4, 8, 84⟩,
  ⟨822, 800, 4, 8, 78⟩,
  ⟨822, 802, 4, 8, 72⟩,
  ⟨822, 804, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range821Keys : erdos1011PriceS10A4L7Range821Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range821Domain 821 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range821Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range821Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range821 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 823) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range821Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range821Keys erdos1011PriceS10A4L7Range821Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range821
